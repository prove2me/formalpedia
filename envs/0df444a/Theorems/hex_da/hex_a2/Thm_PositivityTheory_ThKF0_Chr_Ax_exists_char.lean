-- Prove2me | Theorems.hex_da.hex_a2.Thm_PositivityTheory_ThKF0_Chr_Ax_exists_char
-- name    : PositivityTheory.ThKF0.Chr.Ax.exists_char
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:13:51.690714+00:00
-- url     : https://prove2.me/theorems/daa2e551-048f-5eed-baa2-99717ce6e530
-- title:
--   Ax: exists char
-- statement:
--   The Ax construction uses the exists char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/DetConjMulVec.lean#L17-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/DetConjMulVec.lean#L17-L62

import Definitions.hex_e2.hex_52.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_BoxCancel
import Definitions.hex_47.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryDoubledBlockDiagOneStatement
import Definitions.hex_d2.hex_99.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_DetConjMulVec
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Chr
open Matrix GlobalTheory.WeilM
variable {R : Type} [CommRing R] [Invertible (2 : R)] {κ κ₁ : Type} [Fintype κ] [Fintype κ₁] {C : TestClass R} {ψ : AddChar R ℂ}
  {S : V R κ ≃ₗ[R] V R κ} {j : κ₁ → κ} {e : ((κ → R) → ℂ) →ₗ[ℂ] ((κ₁ → R) → ℂ)}

theorem PositivityTheory.ThKF0.Chr.Ax.exists_char (h : Ax C ψ) (hS : IsSp S) (hj : Function.Injective j) (he : IsE C ψ S j e) {G : Type} [Group G]
    [TopologicalSpace G] {om : G →* Module.End ℂ ((κ → R) → ℂ)} {om₁ : G →* Module.End ℂ ((κ₁ → R) → ℂ)}
    (p : ∀ g, ∀ φ ∈ C.sp κ, om g φ ∈ C.sp κ) (a : ∀ g, ∀ l ∈ C.adm κ, l ∘ₗ om g ∈ C.adm κ)
    (a₁ : ∀ g, ∀ l ∈ C.adm κ₁, l ∘ₗ om₁ g ∈ C.adm κ₁) (c : IsContOn C om) (c₁ : IsContOn C om₁)
    (hl : ∀ g w w₁, Rel S j w w₁ → ∃ w' w₁', Rel S j w' w₁' ∧ (∀ φ ∈ C.sp κ, om g (schr ψ w φ) = schr ψ w' (om g φ)) ∧
      ∀ φ ∈ C.sp κ₁, om₁ g⁻¹ (schr ψ w₁' φ) = schr ψ w₁ (om₁ g⁻¹ φ)) :
    ∃ A : G →* ℂˣ, Continuous A ∧ ∀ g, ∀ φ ∈ C.sp κ, e (om g φ) = (A g : ℂ) • om₁ g (e φ) := by sorry
