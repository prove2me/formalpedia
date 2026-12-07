-- Prove2me | Theorems.hex_d6.hex_ed.Thm_GlobalTheory_PlaceOfLocalBesselType_isType_of_isHCTypeW
-- name    : GlobalTheory.PlaceOfLocalBesselType.isType_of_isHCTypeW
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:47:45.124133+00:00
-- url     : https://prove2.me/theorems/d6edf71a-f042-538e-84fb-2d5cf9e37842
-- title:
--   Place Of Local Bessel Type: is Type of is HCType W
-- statement:
--   The Place Of Local Bessel Type construction uses the is Type of is HCType W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsPlaceOfLocalBesselDatumInterlacing.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsPlaceOfLocalBesselDatumInterlacing.lean#L18-L24

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ThresholdProductsBounded
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_30.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsPlaceWithVectors
import Definitions.hex_20.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliParamMemIntAddHalf
import Definitions.hex_32.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapParamOfIsHCTypeW
import Definitions.hex_e6.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsType
import Definitions.hex_14.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PlExists
import Definitions.hex_10.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNormalisedLocalBesselDatumStatement
import Definitions.hex_d0.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPlaceOfLocalBesselDatumInterlacing
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.QuantumDeterminants GlobalTheory.ThA
open GlobalTheory GlobalTheory.PlaceOfLocalBesselType

theorem GlobalTheory.PlaceOfLocalBesselType.isType_of_isHCTypeW (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (u : Fin k → ℝ) (U : ℕ → ℝ) (Wp : Type)
    [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] (π : B.Mat k r → (Wp →L[ℂ] Wp))
    (hz : inWb k r z) (hT : 0 < Tz k r z) (hπ : Formalism.MainNotions.S.IsHCTypeW k r z u π)
    (hU : ∀ i : Fin k, U (i.val + 1) = u i) : Q.IsType k r z π U := by sorry
