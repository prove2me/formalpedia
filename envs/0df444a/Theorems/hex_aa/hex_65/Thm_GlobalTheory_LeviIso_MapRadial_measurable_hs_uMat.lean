-- Prove2me | Theorems.hex_aa.hex_65.Thm_GlobalTheory_LeviIso_MapRadial_measurable_hs_uMat
-- name    : GlobalTheory.LeviIso.MapRadial.measurable_hs_uMat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:54:48.865259+00:00
-- url     : https://prove2.me/theorems/aa65431a-02ff-5b59-8696-b21d9be134b2
-- title:
--   Map Radial: measurable hs u Mat
-- statement:
--   The Map Radial construction uses the measurable hs u Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsRadialMapUnitaryLeviBlockProduct.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsRadialMapUnitaryLeviBlockProduct.lean#L22-L26

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_4b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeWholeGroup
import Definitions.hex_fe.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarComplexGLMatricesConjAndSingularNull
import Definitions.hex_71.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HilbertSchmidtEqReTrace
import Definitions.hex_b0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasEuclideanBallVolumeSublevelAsymptoticsProdStatement
import Definitions.hex_51.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasEuclideanBallVolumeHaarComplexGLInverseStatement
import Definitions.hex_76.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EuclideanBallAsymptoticsFinitePiStatement
import Definitions.hex_d2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRadialMapUnitaryLeviBlockProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open GlobalTheory GlobalTheory.LeviIso GlobalTheory.LeviIso.MapRadial

theorem GlobalTheory.LeviIso.MapRadial.measurable_hs_uMat {n : ℕ} (ε : Fin n → Bool) :
    Measurable fun g : Formalism.REAL.UJ ε => Formalism.REAL.hs (uMat g - 1) := by sorry
