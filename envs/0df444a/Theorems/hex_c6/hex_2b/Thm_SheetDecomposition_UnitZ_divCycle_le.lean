-- Prove2me | Theorems.hex_c6.hex_2b.Thm_SheetDecomposition_UnitZ_divCycle_le
-- name    : SheetDecomposition.UnitZ.divCycle_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:17:18.727127+00:00
-- url     : https://prove2.me/theorems/c62bfd2f-dad2-5265-96d4-64e1503b88a0
-- title:
--   Unit Z: div Cycle le
-- statement:
--   The Unit Z construction uses the div Cycle le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushUnit.lean#L115-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushUnit.lean#L115-L148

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

theorem SheetDecomposition.UnitZ.divCycle_le (P : Ideal (MRing ι k)) (hP : P.IsPrime) (f g : MRing ι k) (hf : f ∉ P) (hg : g ∉ P)
    (W : Ideal (MRing ι k)) (hW : W.IsPrime) (hPW : P ≤ W) (N : ℕ)
    (h : ∀ m : ℕ, ∃ s r, s ∉ W ∧ s * (g ^ N * f ^ m) - r * g ^ m ∈ P) : divCycle P g W ≤ divCycle P f W := by sorry
