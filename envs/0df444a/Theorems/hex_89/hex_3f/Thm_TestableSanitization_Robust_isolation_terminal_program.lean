-- Prove2me | Theorems.hex_89.hex_3f.Thm_TestableSanitization_Robust_isolation_terminal_program
-- name    : TestableSanitization.Robust.isolation_terminal_program
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:00:25.167503+00:00
-- url     : https://prove2.me/theorems/893ff142-65e9-5ca1-b122-6b15e4a2052a
-- title:
--   Isolation test with terminal resource counters and a two-vector memory layout
-- statement:
--   For each dimension $d\ge1$, $\alpha>1$, $0<\eta,\zeta<1/2$ and $\mu>0$, construct an admissible randomized real-RAM program $P$. On inputs $[d,\alpha,\eta,\zeta,\mu,r]$ it must meet the following terminal specification for every $r>0$, measurable binary classifier $f$ and every stream.
--
--   Set $L=\alpha r$, $b=bParam(d,L,r)$, $m=mParam(\eta/3,\zeta)$ and $K=KParam(b,m,\zeta)$. Use samples $i$ and ball draws $iK+j$ for $0\le i<m$, $0\le j<K$. At some finite step the machine must have accepted if the isolation statistic is at most $\eta/3$ and rejected otherwise. At that step it must have used at most $m$ samples, $m(K+1)$ queries and $1024dm(K+1)$ work.
--
--   On acceptance the first six memory cells must retain the inputs in order. The next $2d$ cells, starting at address six, must contain the first $2d$ uniform scalar draws in order. All other cells are unrestricted. The numerical work allowance and memory layout are specific to this implementation problem.
-- source:
--   Implementation subgoal of TestableSanitization.Robust.cube_loop_programs based on Cai et al., Testable Sanitization via Boundary Geometry, Algorithm 3 p. 23 and Eq. (4) p. 24. The explicit terminal bounds and memory interface are proposed here.

import Mathlib
import Definitions.hex_80.hex_03.Def_TestableSanitization_Robust_Sanitizer
import Definitions.hex_79.hex_33.Def_TestableSanitization_Robust_Params

open MeasureTheory

namespace TestableSanitization.Robust

theorem isolation_terminal_program (d : ℕ) (α η ζ μ : ℝ) (hd : 1 ≤ d) (hα : 1 < α)
    (hη : 0 < η) (hη' : η < 1/2) (hζ : 0 < ζ) (hζ' : ζ < 1/2) (hμ : 0 < μ) :
    ∃ P : Program, Admissible P ∧
      ∀ r : ℝ, 0 < r → ∀ f : Pt d → ℝ, IsClassifier f → ∀ ω : Streams d,
        let L := α*r
        let b := bParam d L r
        let m := mParam (η/3) ζ
        let K := KParam b m ζ
        let stat := isoStat f L b m K (fun i => ω.1 i.val,
          fun i j => ω.2.2 (i.val * K + j.val))
        ∃ t : ℕ,
          let S := run P d f ω (initial d (inputs d α η ζ μ r)) t
          S.status = (if stat ≤ η/3 then Status.accepted else Status.rejected) ∧
          S.samples ≤ m ∧ S.queries ≤ m * (K+1) ∧ S.work ≤ 1024 * d * m * (K+1) ∧
          (S.status = Status.accepted →
            (∀ j : Fin 6, S.cfg.mem j.val = (inputs d α η ζ μ r).getD j.val 0) ∧
            (∀ j : Fin (2*d), S.cfg.mem (6 + (j.val : ℤ)) = (ω.2.1 j.val : ℝ))) := by sorry

end TestableSanitization.Robust
