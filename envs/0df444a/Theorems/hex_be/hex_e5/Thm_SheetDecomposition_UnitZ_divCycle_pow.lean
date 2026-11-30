-- Prove2me | Theorems.hex_be.hex_e5.Thm_SheetDecomposition_UnitZ_divCycle_pow
-- name    : SheetDecomposition.UnitZ.divCycle_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:17:17.201698+00:00
-- url     : https://prove2.me/theorems/bee52b8c-cb97-5ad3-8587-a4a2ea28fc3f
-- title:
--   Unit Z: div Cycle pow
-- statement:
--   The Unit Z construction uses the div Cycle pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushUnit.lean#L107-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushUnit.lean#L107-L113

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_c4.hex_a9.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
open SheetDecomposition.UnitZ
variable {k : Type} [Field k] {K : Type} [Fintype K] {ι : K → Type} [∀ b, Fintype (ι b)]

theorem SheetDecomposition.UnitZ.divCycle_pow (P : Ideal (MRing ι k)) (hP : P.IsPrime) (f : MRing ι k) (hf : f ∉ P) (W : Ideal (MRing ι k)) (m : ℕ) :
    divCycle P (f ^ m) W = m * divCycle P f W := by sorry
