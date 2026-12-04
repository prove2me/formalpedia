-- Prove2me | Theorems.hex_81.hex_35.Thm_GlobalTheory_AmpModel_lin_secOver
-- name    : GlobalTheory.AmpModel.lin_secOver
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:43:45.242248+00:00
-- url     : https://prove2.me/theorems/81352f78-0b08-5999-ba26-aad844fafdfa
-- title:
--   Amp Model: lin sec Over
-- statement:
--   The Amp Model construction uses the lin sec Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EqOfValFGeneric.lean#L237-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EqOfValFGeneric.lean#L237-L258

import Mathlib
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_0c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LinearIndependentOfDetMemNonZeroDivisors
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_7e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardZerosOnTorsionLeOfSymmetricVeryAmple
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_b2.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOfValFGeneric
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AmpModel
variable {Z : Scheme.{0}} (G : Over Z) {L : LB G.left} (N : ℕ)

theorem GlobalTheory.AmpModel.lin_secOver {W W₁ W₂ : Z.Opens} {n : ℕ} {σ : ∀ j, Γ(G.left, G.hom ⁻¹ᵁ W₁ ⊓ (powAlong L N (𝟙 _)).U j)}
    (hσ : σ ∈ secOn (powAlong L N (𝟙 _)) (G.hom ⁻¹ᵁ W₁))
    {τ : Fin n → ∀ j, Γ(G.left, G.hom ⁻¹ᵁ W₂ ⊓ (powAlong L N (𝟙 _)).U j)}
    (hτ : ∀ i, τ i ∈ secOn (powAlong L N (𝟙 _)) (G.hom ⁻¹ᵁ W₂)) (h₁ : W ≤ W₁) (h₂ : W ≤ W₂) (m : Fin n → Γ(Z, W))
    (H : ∀ (Y : Scheme.{0}) (r : Y ⟶ G.left) (y : Y) (j), G.hom (r y) ∈ W → r y ∈ (powAlong L N (𝟙 _)).U j →
      gs r y _ (σ j) = ∑ i, gs (r ≫ G.hom) y W (m i) * gs r y _ (τ i j))
    (h : Over.mk W.ι ⟶ Over.mk W₂.ι) (c : Fin n → Γ(W.toScheme, ⊤)) (hc : ∀ i, c i = W.topIso.inv.hom (m i)) :
    LN.Lin G L N h (fun i => secOver G N (hτ i) (Over.mk W₂.ι) (fun t => t.2)) c
      (secOver G N hσ (Over.mk W.ι) (fun t => h₁ t.2)) := by sorry
