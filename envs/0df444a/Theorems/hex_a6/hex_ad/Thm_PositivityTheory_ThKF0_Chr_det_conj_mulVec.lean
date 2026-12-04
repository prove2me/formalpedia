-- Prove2me | Theorems.hex_a6.hex_ad.Thm_PositivityTheory_ThKF0_Chr_det_conj_mulVec
-- name    : PositivityTheory.ThKF0.Chr.det_conj_mulVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:13:28.13907+00:00
-- url     : https://prove2.me/theorems/a6ad0b63-748a-5487-8a03-7195bec7fa69
-- title:
--   Chr: det conj mul Vec
-- statement:
--   The Chr construction uses the det conj mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/DetConjMulVec.lean#L73-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/DetConjMulVec.lean#L73-L83

import Definitions.hex_e2.hex_52.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_BoxCancel
import Definitions.hex_47.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryDoubledBlockDiagOneStatement
import Definitions.hex_d2.hex_99.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_DetConjMulVec
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
variable {R : Type} [CommRing R] [Invertible (2 : R)] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α α₁ β κ κ₁ : Type} [Fintype α] [DecidableEq α] [Fintype α₁] [DecidableEq α₁] [Fintype β] [DecidableEq β]
  [Fintype κ] [Fintype κ₁] {C : TestClass R} {ψ : AddChar R ℂ} {ξ : E}
  {JA : Matrix α α E} {JA₁ : Matrix α₁ α₁ E} {J : Matrix β β E} {ι : Matrix α α₁ E} {x y : α → E}
  {S : V R κ ≃ₗ[R] V R κ} {j : κ₁ → κ} {e : ((κ → R) → ℂ) →ₗ[ℂ] ((κ₁ → R) → ℂ)}
omit [Invertible (2 : R)]

theorem PositivityTheory.ThKF0.Chr.det_conj_mulVec [Module.Free R E] [Module.Finite R E] {ρ : Type} (θ : (β → E) ≃ₗ[R] (ρ → R)) (t : GL β E) :
    ∃ g : (ρ → R) ≃ₗ[R] (ρ → R), (∀ b, g (θ b) = θ (t.1 *ᵥ b)) ∧
      LinearEquiv.det g = Units.map (Algebra.norm R : E →* R) (GeneralLinearGroup.det t) := by sorry
