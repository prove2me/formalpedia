-- Prove2me | Theorems.hex_d2.hex_5e.Thm_TestableSanitization_Robust_cube_evaluation_program
-- name    : TestableSanitization.Robust.cube_evaluation_program
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:00:19.256102+00:00
-- url     : https://prove2.me/theorems/d25e53c7-86f9-5a93-94f7-12ba71749655
-- title:
--   Deterministic real-RAM evaluator for the clipped grid and cube loop
-- statement:
--   For $d\ge1$, $\alpha>1$, $0<\eta,\zeta<1/2$ and $\mu>0$, implement the following admissible deterministic real-RAM evaluator. It must terminate at every input $y$ for every $r>0$, measurable binary classifier $f$ and every memory whose first six cells contain $[d,\alpha,\eta,\zeta,\mu,r]$ and next $2d$ cells contain the two length-$d$ blocks $A,B$ of uniform stream values. Other initial cells can be arbitrary, subject to the machine's standard initialization of the evaluation point.
--
--   Use $s=sParam(d,\alpha r,r)$ and set
--   $$t=s/(16d),\quad M=\lceil(r+2\mu/\eta)/t\rceil,\quad n=(2M+1)^d,\quad N=\lceil512n(4d)^{2d}/\zeta\rceil.$$
--   Round each coordinate by flooring $y_i/t$, clipping the integer to $[-M,M]$, then multiplying by $t$ to obtain $Q(y)$. For each $0\le j<N$ reduce $jA+B$ coordinatewise modulo one using representatives in $(-1/2,1/2]$ and multiply by four to obtain $w_j$. Score $f(Q(y)+sw_j)$ inside the closed unit ball in $w_j$ and zero outside. Let $G$ be the ratio of the mean score to the mean absolute score, with zero denominator giving zero.
--
--   Return $-f(y)$ when $(1-f(y)G)/2>3/5$ and $f(y)$ otherwise. Evaluation work is unrestricted. The result must hold for every seed, including boundary cases.
-- source:
--   Original implementation subgoal of TestableSanitization.Robust.cube_loop_programs. The correction radius and flip rule refer to Cai et al., Testable Sanitization via Boundary Geometry, Eqs. (1) and (5), pp. 22–25. The cube loop and memory interface are specific to this reduction.

import Mathlib
import Definitions.hex_80.hex_03.Def_TestableSanitization_Robust_Sanitizer
import Definitions.hex_79.hex_33.Def_TestableSanitization_Robust_Params

open MeasureTheory

namespace TestableSanitization.Robust

theorem cube_evaluation_program (d : ℕ) (α η ζ μ : ℝ) (hd : 1 ≤ d) (hα : 1 < α)
    (hη : 0 < η) (hη' : η < 1/2) (hζ : 0 < ζ) (hζ' : ζ < 1/2) (hμ : 0 < μ) :
    ∃ E : Program, Admissible E ∧ Deterministic E ∧
      ∀ r : ℝ, 0 < r → ∀ f : Pt d → ℝ, IsClassifier f → ∀ (ω : Streams d) (mem : ℤ → ℝ),
        (∀ j : Fin 6, mem j.val = (inputs d α η ζ μ r).getD j.val 0) →
        (∀ j : Fin (2*d), mem (6 + (j.val : ℤ)) = (ω.2.1 j.val : ℝ)) →
        let L := α*r
        let s := sParam d L r
        let t := s / (16 * (d:ℝ))
        let M := ⌈(r + μ / (η / 2))/t⌉₊
        let Q := fun y : Pt d => (WithLp.toLp 2 (fun i : Fin d =>
          t * (↑(max (-(M:ℤ)) (min (M:ℤ) ⌊y i / t⌋)) : ℝ)) : Pt d)
        let n := (2*M+1)^d
        let N := ⌈512 * (n:ℝ) / (ζ * ((1 / (4 * (d:ℝ)))^d)^2)⌉₊
        let W := fun x : Fin d → UnitAddCircle =>
          (4:ℝ) • (WithLp.toLp 2 (UnitAddTorus.measurableEquivPiIoc
            (fun _ : Fin d => (-1/2:ℝ)) x).val : Pt d)
        let g := fun (y : Pt d) (x : Fin d → UnitAddCircle) =>
          (Metric.closedBall (0 : Pt d) 1).indicator (fun w => f (Q y + s • w)) (W x)
        let S := fun ω : Streams d =>
          ((fun i : Fin d => ((ω.2.1 i.val : ℝ) : UnitAddCircle)),
           (fun i : Fin d => ((ω.2.1 (d+i.val) : ℝ) : UnitAddCircle)))
        let avg := fun (h : (Fin d → UnitAddCircle) → ℝ) (ω : Streams d) =>
          (∑ j : Fin N, h (j.val • (S ω).1 + (S ω).2)) / N
        let G := fun i ω => avg (g i) ω / avg (fun x => |g i x|) ω
        ∀ y, EvalsTo E d f mem y (if 3/5 < (1 - f y * G y ω)/2 then -f y else f y) := by sorry

end TestableSanitization.Robust
