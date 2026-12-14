-- Prove2me | Theorems.hex_d9.hex_9b.Thm_AdvFTQC_Codes_lemma_4_4
-- name    : AdvFTQC.Codes.lemma_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T07:26:38.870974+00:00
-- url     : https://prove2.me/theorems/d99b6429-d50a-5aeb-b0c7-dc284e324b53
-- title:
--   Lemma 4.4 — $C_Z$ and $C_Z\cap C_X^\perp$ as weighted multivariate evaluation codes
-- statement:
--   Let $F=\mathbb F_q$ be a finite field, $u$ a positive integer, and $(\ell_i,A_i,E_i,\beta_i)_{i\in[u]}$ data as in Definition 4.1. Let $(C_X,C_Z)=C(q,u,(\ell_i,A_i,E_i,\beta_i)_{i\in[u]})$, $E=E_1\times\dots\times E_u$, $A=A_1\times\dots\times A_u$, and $\beta=\bigotimes_i\beta_i$, so that $\beta(x)=\prod_i\beta_i(x_i)$. Then
--   $$C_Z=\beta*\mathrm{ev}_E\big(F[X_1,\dots,X_u]^{\prod_i[0,\ell_i)}\big),\qquad C_Z\cap C_X^\perp=\beta*\mathrm{ev}_E\big(F[X_1,\dots,X_u]^{\prod_i[0,\ell_i)}_A\big).$$
--
--   Differences from the source:
--   - encoding: $[u]$ with $u$ a positive integer → `Fin u` with `0 < u`; reason: relabelling; same instances.
--   - encoding: $E=E_1\times\dots\times E_u\subseteq F^u$ → the coordinate type `∀ i, E i`, with $\mathrm{ev}_E$ evaluating at the point with coordinates `x i`; $\prod_i[0,\ell_i)$ → `Set.univ.pi (fun i => Set.Ico 0 ℓᵢ)` in $\mathbb R^u$; reason: the map from the product type to $E$ is a bijection; same instances.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 4.4, p. 35

import Mathlib
import Definitions.hex_63.hex_78.Def_AdvFTQC_Codes_LinearCode
import Definitions.hex_f9.hex_4b.Def_AdvFTQC_Codes_PolyEvaluation
import Definitions.hex_2b.hex_5d.Def_AdvFTQC_Codes_PolyEvalProductCode

namespace AdvFTQC.Codes

/-- **Lemma 4.4** (arXiv:2608.16857v2, p. 35). Define all variables as in Definition 4.1, and let
`β = ⊗_{i ∈ [u]} βᵢ`. Then
`C_Z = β ∗ ev_E(F_q[X₁, …, X_u]^{∏ᵢ [0,ℓᵢ)})` and
`C_Z ∩ C_X^⊥ = β ∗ ev_E(F_q[X₁, …, X_u]^{∏ᵢ [0,ℓᵢ)}_A)`,
with `E = E₁ × ⋯ × E_u` and `A = A₁ × ⋯ × A_u`. -/
theorem lemma_4_4 {F : Type*} [Field F] [Fintype F] (u : ℕ) (hu : 0 < u)
    (D : PolyEvalData F (Fin u)) (hD : D.WellDefined) :
    D.code.CZ =
        weightCode D.tensorWeight
          ((polySpace F (Set.univ.pi fun i => Set.Ico (0 : ℝ) (D.ℓ i))).map
            (evalAt F D.point)) ∧
      D.code.CZ ⊓ dual D.code.CX =
        weightCode D.tensorWeight
          ((polySpaceVanishing F (Set.univ.pi fun i => Set.Ico (0 : ℝ) (D.ℓ i)) D.setA).map
            (evalAt F D.point)) := by sorry

end AdvFTQC.Codes
