-- Prove2me | Theorems.hex_a6.hex_5f.Thm_GlobalTheory_SeeSaw_TupModel_down
-- name    : GlobalTheory.SeeSaw.TupModel.down
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T04:06:10.396277+00:00
-- url     : https://prove2.me/theorems/a65f76e0-bd13-5b10-bd4f-f533ada8f066
-- title:
--   Tup Model: down
-- statement:
--   The Tup Model construction uses the down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/StepVanOfStepX.lean#L220-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/StepVanOfStepX.lean#L220-L248

import Mathlib
import Definitions.hex_37.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLastX
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsClosedOfLocallyCompactSpace
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StepVanOfStepX
import Theorems.hex_65.hex_67.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_up
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_50.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_dn
import Theorems.hex_2c.hex_4f.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_up
import Theorems.hex_ab.hex_b3.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_down
import Theorems.hex_c3.hex_73.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_up
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.TupModel
variable {D : D7} {u : D.what₂.Word}
variable (d : Dat D u) (hb : d.Base)
variable {c : Comm D} {𝒯 : Type} (t : 𝒯 → Tup c)

theorem GlobalTheory.SeeSaw.TupModel.down (ht : ∀ s, (t s).Is) (hS : StepX t) (n : ℕ) (h₀ : 0 + 2 * n + 2 = D.R.m) (I : Type) [Fintype I] (s : I → 𝒯)
    (ψ : ∀ i, (t (s i)).Col 0) (hψ : ∀ i, ψ i ∈ (t (s i)).Ram 0) :
    ∀ k ρ (h : 2 * k + 2 * ρ + 2 = D.R.m) (α : I → ℂ) (G : ∀ i, (t (s i)).CC (2 * k)),
      (∀ y v, ∑ i, α i * (∏ l ∈ Finset.range k, (t (s i)).cV (2 * l) * (t (s i)).cK (2 * l) * (t (s i)).cK (2 * l + 1)) *
        (t (s i)).per (2 * k) ρ h ((t (s i)).up k (ψ i)) (G i) y v = 0) →
      ∀ y v, ∑ i, α i * (∏ j ∈ Finset.range (2 * k), (t (s i)).cI j) * (t (s i)).per 0 n h₀ (ψ i) ((t (s i)).dn (2 * k) (G i)) y v = 0 := by sorry
