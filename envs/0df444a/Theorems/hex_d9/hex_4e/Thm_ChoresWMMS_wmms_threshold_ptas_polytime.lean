-- Prove2me | Theorems.hex_d9.hex_4e.Thm_ChoresWMMS_wmms_threshold_ptas_polytime
-- name    : ChoresWMMS.wmms_threshold_ptas_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:10:29.878217+00:00
-- url     : https://prove2.me/theorems/d94e91de-2bf8-5819-abef-b8fccdbea6ab
-- title:
--   Polytime $(1+\delta)$-estimates of $\min(\alpha,c)\,\mathrm{WMMS}_i$ (PTAS of [21], App. A.2)
-- statement:
--   This is the WMMS-estimation step of the polynomial-time algorithm behind Theorem 2 (Appendix A.2), in the encoding of `ChoresWMMS_Complexity`. It combines the Hochbaum–Shmoys PTAS for makespan on uniform (related) machines with an arithmetic rescaling.
--
--   Fix a rational cap $c\ge1$ and a real accuracy $\delta>0$. There is a function $P$ on bit strings, polynomial-time computable on Cook's one-tape Turing machine, such that for every valid rational instance $I$ (positive weights, nonnegative costs) with agents $1,\dots,n$ and every rational $\alpha\ge1$:
--   $$
--   P\big(\langle I\rangle\,\langle\alpha\rangle\big)=\langle I\rangle\,\langle T_1\rangle\cdots\langle T_n\rangle
--   $$
--   for rationals $T_1,\dots,T_n$ satisfying
--   $$
--   \min(\alpha,c)\,\mathrm{WMMS}_i\ \le\ T_i\ \le\ \min(\alpha,c)\,(1+\delta)\,\mathrm{WMMS}_i\qquad(i=1,\dots,n).
--   $$
--
--   Here $\langle\cdot\rangle$ denotes the platform's self-delimiting binary codes (`RatInstance.code`, `encRat`). The output repeats the instance code and appends the thresholds.
--
--   As Appendix A.2 explains, $\mathrm{WMMS}_i$ is the minimum makespan of scheduling jobs of sizes $v_i(e)$ on machines of speeds $w_j$, scaled by $w_i$. The PTAS of [21] therefore gives a $(1+\delta)$-approximation in time polynomial for fixed $\delta$. These thresholds are the right-hand sides of the corrected linear program in Appendix A.2, with $\alpha$ capped at the constant $c$. The cap keeps the PTAS accuracy constant: with the uncapped accuracy $\epsilon/(2\alpha)$ the running time would depend on the input $\alpha$.
--
--   **Formalization Note** Polynomial time is `CookPvsNP.PolyTimeComputable` on `List Bool`. The cap $c$ is rational so that $\min(\alpha,c)$ is computable from the input.
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (pp. 29-30), the PTAS step citing [21] Hochbaum & Shmoys, 'A polynomial approximation scheme for scheduling on uniform processors', SIAM J. Comput. 17(3):539-551, 1988; thresholds of the second LP on p. 30.

import Definitions.hex_21.hex_44.Def_ChoresWMMS_Complexity

namespace ChoresWMMS

open RatInstance

theorem wmms_threshold_ptas_polytime (c : ℚ) (δ : ℝ) (hc : 1 ≤ c) (hδ : 0 < δ) :
    ∃ P : List Bool → List Bool, CookPvsNP.PolyTimeComputable P ∧
      ∀ (I : RatInstance) (α : ℚ), I.toInstance.Valid → 1 ≤ α →
        ∃ T : Fin (I.nPred + 1) → ℚ,
          P (I.code ++ encRat α) = I.code ++ (List.finRange (I.nPred + 1)).flatMap (fun i => encRat (T i)) ∧
          ∀ i, ((min α c : ℚ) : ℝ) * WMMS I.toInstance i ≤ T i ∧
            (T i : ℝ) ≤ ((min α c : ℚ) : ℝ) * (1 + δ) * WMMS I.toInstance i := by sorry

end ChoresWMMS
