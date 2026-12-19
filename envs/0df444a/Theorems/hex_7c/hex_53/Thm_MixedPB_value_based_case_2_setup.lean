-- Prove2me | Theorems.hex_7c.hex_53.Thm_MixedPB_value_based_case_2_setup
-- name    : MixedPB.value_based_case_2_setup
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:15:24.512527+00:00
-- url     : https://prove2.me/theorems/7c53387d-81be-5f95-a739-21552d846747
-- title:
--   Value-Based Case 2 setup: c(P0') + c(p) > B_MES when v(p) > v*
-- statement:
--   **Setup of Case 2 in the proofs of Theorems 2 and 5.**
--
--   Fix a PB instance with project costs $c(q)>0$, supporter sets $N_q$, satisfaction values $\mu$, and project values $v(q)=|N_q|\mu(q)/c(q)$. Fix pre-selected projects $P_0$ and an MES budget $B_{\text{MES}}$. Recall the threshold value of the Value-Based method.
--
--   - A project $q\notin P_0$ is *eligible* if $c(P_0^{\ge v(q)})+c(q)\le B_{\text{MES}}$, where $P_0^{\ge v(q)}=\{q'\in P_0: v(q')\ge v(q)\}$ is the *upper contour* of $q$.
--   - The threshold value $v^*$ is the largest value of an eligible project, or $0$ if there is none.
--
--   Let $p\notin P_0$ with $v(p)>v^*$, and let $P_0'=P_0^{\ge v(p)}$. Then
--
--   1. $c(P_0')+c(p)>B_{\text{MES}}$,
--   2. $P_0'\subseteq P_0$, and
--   3. $v(q)\ge v(p)$ for every $q\in P_0'$.
--
--   This is the opening of Case 2 in the proofs of Theorem 2 and Theorem 5: "there exists $P_0'\subset P_0$ with $c(P_0')+c(p)>B_{\text{MES}}$ and $v(p')\ge v(p)$ for each $p'\in P_0'$, as $p$ was not selected and $v(p)>v^*$."
--
--   **Formalization Note** Uses `IsThresholdValue`, `ThresholdEligible`, `upperContour`, and `projectValue` from `Definitions.Def_MixedPB_ValueBased`.
-- source:
--   arXiv:2606.23320v2, Section 4, proof of Theorem 2, Case 2 (first sentence), and Appendix, proof of Theorem 5, Case 2; Section 3, Method 4 (threshold value v*)

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

/-- Setup of Case 2 in the proofs of Theorems 2 and 5: if the threshold value `v*` of the
Value-Based method is below `v(p)` for a project `p ∉ P₀`, then the pre-selected projects of
value at least `v(p)` (the upper contour `P₀'` of `p`) satisfy `c(P₀') + c(p) > B_MES`. -/
theorem value_based_case_2_setup {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (B_MES : ℝ) (P₀ : Finset P) (vstar : ℝ)
    (hT : IsThresholdValue I μ B_MES P₀ vstar) (p : P) (hpP : p ∉ P₀)
    (hv : vstar < projectValue I μ p) :
    B_MES < costSet I (upperContour I μ P₀ p) + I.cost p ∧ upperContour I μ P₀ p ⊆ P₀ ∧
      ∀ q ∈ upperContour I μ P₀ p, projectValue I μ p ≤ projectValue I μ q := by sorry

end MixedPB
