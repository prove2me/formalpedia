-- Prove2me | Theorems.hex_5c.hex_c3.Thm_GlobalTheory_OneVectorMean_qEps_smul
-- name    : GlobalTheory.OneVectorMean.qEps_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:03:44.020622+00:00
-- url     : https://prove2.me/theorems/5cc3d25c-86c7-5453-bd2e-8ea6e0f626f2
-- title:
--   One Vector Mean: q Eps smul
-- statement:
--   The One Vector Mean construction uses the q Eps smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelMeanCcOfOneVectorCc.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelMeanCcOfOneVectorCc.lean#L23-L25

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_dc.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelMeanOfWeilSiegel
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureGaussian
import Definitions.hex_69.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmEulerProductDiscrUnramified
import Definitions.hex_d7.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsOrthComplementOfUnitVectorAtRealPlace
import Definitions.hex_22.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnramifiedAdditiveCharacterConductor
import Definitions.hex_43.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ArchimedeanDensityProductTestFunctionAtSignStatement
import Definitions.hex_8f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousDensitySelfDualLatticeIndicatorAtUnitStatement
import Definitions.hex_1a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelMeanCcOfOneVectorCc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Count GlobalTheory.GaussMean
open Formalism.MainNotions.S (AutInst uMat)
open scoped TensorProduct Pointwise Topology
noncomputable section
open GlobalTheory GlobalTheory.OneVectorMean

theorem GlobalTheory.OneVectorMean.qEps_smul {n : ℕ} (ε : Fin n → Bool) (r : ℝ) (y : Fin n → ℂ) : qEps ε (r • y) = r ^ 2 * qEps ε y := by sorry
