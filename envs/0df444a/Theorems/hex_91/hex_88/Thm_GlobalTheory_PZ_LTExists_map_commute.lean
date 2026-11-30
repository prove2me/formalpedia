-- Prove2me | Theorems.hex_91.hex_88.Thm_GlobalTheory_PZ_LTExists_map_commute
-- name    : GlobalTheory.PZ.LTExists.map_commute
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:07:08.516665+00:00
-- url     : https://prove2.me/theorems/9188db03-0f36-50c7-a49c-3a8b7ba3d7f5
-- title:
--   LTExists: map commute
-- statement:
--   The LTExists construction uses the map commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankInfMaximalUnramified.lean#L132-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankInfMaximalUnramified.lean#L132-L144

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_2f.hex_ee.Def_GroundTheory_LocalFields_LubinTateUnramified
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_a9.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramified
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup IntermediateField
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTExists
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {Ω : Type} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra F Ω] [ValuativeExtension F Ω] [Algebra.IsAlgebraic F Ω]

theorem GlobalTheory.PZ.LTExists.map_commute {A B : Type} [CommRing A] [CommRing B] (h : A →+* B) (π : A) {q : ℕ} (hq : q ≠ 0)
    (φ : PowerSeries A) (hc : PowerSeries.C π * φ + φ ^ q =
      PowerSeries.subst (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q) φ) :
    PowerSeries.C (h π) * PowerSeries.map h φ + PowerSeries.map h φ ^ q =
      PowerSeries.subst (PowerSeries.C (h π) * PowerSeries.X + PowerSeries.X ^ q)
        (PowerSeries.map h φ) := by sorry
