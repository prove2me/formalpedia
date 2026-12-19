-- Prove2me | Theorems.hex_ad.hex_8b.Thm_TestableSanitization_Robust_cube_loop_programs
-- name    : TestableSanitization.Robust.cube_loop_programs
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-19T08:47:10.487534+00:00
-- url     : https://prove2.me/theorems/ad8bf99a-aa40-5911-a22c-3f6d639a1797
-- title:
--   Real-RAM implementation of the isolation test and a deterministic cube sampling loop
-- statement:
--   Implement the following explicit loops on the mission's real RAM. Find universal $C>0$ and natural $k$ and, for each $d\ge1$, $\alpha>1$, $0<\eta,\zeta<1/2$, $\mu>0$, admissible construction and evaluation programs $P,E$ with $E$ deterministic. The specifications below hold for every $r>0$, measurable binary classifier $f$, and every stream.
--
--   **Construction.** Use $L=\alpha r$, the radii and thresholds $s,b$ of Eq. (1), and the counts $m,K$ of Eq. (4) with $a=\eta/3$. Accept exactly when the empirical isolation statistic on points $i$ and ball draws $iK+j$ is at most $a$, using zero-based indices. The first two blocks of $d$ scalar uniform draws give vectors $A,B$ modulo one. These vectors and the input parameters can be retained for evaluation.
--
--   **Evaluation.** Every accepting memory must give a total evaluator. Set
--   $$t=\frac{s}{16d},\quad M=\left\lceil\frac{r+2\mu/\eta}{t}\right\rceil,\quad n=(2M+1)^d,\quad N=\left\lceil\frac{512n(4d)^{2d}}{\zeta}\right\rceil.$$
--   For input $y$, form $Q(y)$ by flooring each $y_i/t$, clipping the resulting integer to $[-M,M]$ and multiplying by $t$. For $0\le j<N$ take the coordinate representatives of $jA+B$ in $(-1/2,1/2]$ and multiply them by four to get $w_j$. Use the score $v_j=f(Q(y)+s w_j)$ when $\|w_j\|\le1$ and zero otherwise. Let $G$ be the average of the scores divided by the average of their absolute values, using zero for a zero denominator. Flip $f(y)$ exactly when $(1-f(y)G)/2>3/5$.
--
--   **Costs.** Write $H=\log(1/\zeta)/\eta$ and $J=H\log(H/\zeta)(L/s)^d$. At every step on every stream the construction costs must be at most $CH+C$ samples, $CJ+C$ queries and
--   $$C(dJ+d^2\log(1+\mu/r))\log^k(2+d+1/\eta+1/\zeta)+C$$
--   work. Evaluation must terminate but its work is unrestricted. In particular the large loop of length $N$ can be deferred to evaluation. This is an implementation subgoal for the two-vector approach, with no probabilistic accuracy assumptions.
-- source:
--   Original algorithmic subgoal for TestableSanitization.Robust.torus_ratio_programs. Based on Cai et al., Testable Sanitization via Boundary Geometry, Theorem 1 p. 9, Eqs. (1), (4) and Algorithm 3 pp. 22–24. The explicit grid, two stored vectors, and cube loop are proposed in this reduction.

import Mathlib
import Definitions.hex_80.hex_03.Def_TestableSanitization_Robust_Sanitizer
import Definitions.hex_79.hex_33.Def_TestableSanitization_Robust_Params

open MeasureTheory

namespace TestableSanitization.Robust

theorem cube_loop_programs :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
      ∀ (d : ℕ) (α η ζ μ : ℝ), 1 ≤ d → 1 < α → 0 < η → η < 1 / 2 → 0 < ζ → ζ < 1 / 2 → 0 < μ →
        ∃ P E : Program, Admissible P ∧ Admissible E ∧ Deterministic E ∧
          (∀ r : ℝ, 0 < r → ∀ f : Pt d → ℝ, IsClassifier f →
            let L := α*r
            let b := bParam d L r
            let m := mParam (η/3) ζ
            let K := KParam b m ζ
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
            ∀ ω : Streams d,
              (Accepts P d f (inputs d α η ζ μ r) ω ↔
                isoStat f L b m K (fun i => ω.1 i.val,
                  fun i j => ω.2.2 (i.val * K + j.val)) ≤ η / 3) ∧
              ∀ M, AcceptsWith P d f (inputs d α η ζ μ r) ω M →
                EvalTotal E d f M ∧
                outputFn E d f M = fun y =>
                  if 3 / 5 < (1 - f y * G y ω) / 2 then -f y else f y) ∧
          CostBounded d α η ζ μ
            (fun _ => C * (Real.log (1 / ζ) / η) + C)
            (fun r => C * ((Real.log (1 / ζ) / η) * Real.log ((Real.log (1 / ζ) / η) / ζ) *
              (α * r / sParam d (α * r) r) ^ d) + C)
            (fun r => C * ((d : ℝ) * ((Real.log (1 / ζ) / η) *
              Real.log ((Real.log (1 / ζ) / η) / ζ) * (α * r / sParam d (α * r) r) ^ d) +
              (d : ℝ) ^ 2 * Real.log (1 + μ / r)) *
              Real.log (2 + d + 1 / η + 1 / ζ) ^ k + C)
            P := by sorry

end TestableSanitization.Robust
