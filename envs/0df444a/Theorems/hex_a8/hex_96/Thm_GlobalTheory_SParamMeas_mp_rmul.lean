-- Prove2me | Theorems.hex_a8.hex_96.Thm_GlobalTheory_SParamMeas_mp_rmul
-- name    : GlobalTheory.SParamMeas.mp_rmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:42:00.060625+00:00
-- url     : https://prove2.me/theorems/a896e8d9-69b0-5a6c-8714-4e095d1d6d1b
-- title:
--   SParam Meas: mp rmul
-- statement:
--   The SParam Meas construction uses the mp rmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselSubgroupParameterMeasurePreserving.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselSubgroupParameterMeasurePreserving.lean#L34-L36

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_e2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotent
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_39.hex_56.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSubgroupParameterMeasurePreserving
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SParamMeas
open Formalism.QuantumDeterminants
variable {k r : ℕ}

theorem GlobalTheory.SParamMeas.mp_rmul {U : Set (B.Mat k r)} {μ : Measure (Mt k r)} (h : B.IsHaarOn U μ) {a : B.Mat k r} (ha : a ∈ U) :
    MeasurePreserving (B.rmulF a) μ μ := by sorry
