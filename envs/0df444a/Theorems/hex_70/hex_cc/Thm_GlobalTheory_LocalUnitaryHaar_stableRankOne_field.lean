-- Prove2me | Theorems.hex_70.hex_cc.Thm_GlobalTheory_LocalUnitaryHaar_stableRankOne_field
-- name    : GlobalTheory.LocalUnitaryHaar.stableRankOne_field
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:34:48.731931+00:00
-- url     : https://prove2.me/theorems/70cca2ff-fdc9-5564-af89-3127afe93e2e
-- title:
--   Local Unitary Haar: stable Rank One field
-- statement:
--   The Local Unitary Haar construction uses the stable Rank One field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalUnitaryGroupTupleHaarInvariant.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalUnitaryGroupTupleHaarInvariant.lean#L16-L25

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_90.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_OrthogonalInvarianceOfStableRankOne
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_89.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTupleHaarInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.LocalUnitaryHaar
open PI.VolSemiDirect.W.Cj Measure
open scoped NNReal Matrix

theorem GlobalTheory.LocalUnitaryHaar.stableRankOne_field (K : Type) [Field K] : HasStableRangeOne K := by sorry
