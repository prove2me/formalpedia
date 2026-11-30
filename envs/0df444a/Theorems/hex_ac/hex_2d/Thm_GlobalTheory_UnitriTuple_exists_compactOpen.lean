-- Prove2me | Theorems.hex_ac.hex_2d.Thm_GlobalTheory_UnitriTuple_exists_compactOpen
-- name    : GlobalTheory.UnitriTuple.exists_compactOpen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:17:03.567615+00:00
-- url     : https://prove2.me/theorems/ac2db795-aefa-5aeb-8354-ccff25badee5
-- title:
--   Unitri Tuple: exists compact Open
-- statement:
--   The Unitri Tuple construction uses the exists compact Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitriangularColumnOpsPreserveHaarTuplesHermitia.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitriangularColumnOpsPreserveHaarTuplesHermitia.lean#L10-L21

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_95.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NilpotentOfStrict
import Definitions.hex_12.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularColumnOpsPreserveHaarTuplesHermitia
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
open GlobalTheory GlobalTheory.UnitriTuple

theorem GlobalTheory.UnitriTuple.exists_compactOpen (k G : Type*) [NormedField k] [IsUltrametricDist k] [ProperSpace k]
    [AddCommGroup G] [Module k G] [Module.Finite k G] [TopologicalSpace G] [IsModuleTopology k G] :
    ∃ K : AddSubgroup G, IsOpen (K : Set G) ∧ IsCompact (K : Set G) := by sorry
