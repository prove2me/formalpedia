-- Prove2me | Theorems.hex_83.hex_76.Thm_GlobalTheory_DegCnt_DualPos_pr_zero
-- name    : GlobalTheory.DegCnt.DualPos.pr_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:17:40.379908+00:00
-- url     : https://prove2.me/theorems/83766749-edf9-5337-b7e9-9124b78c02ec
-- title:
--   Dual Pos: pr zero
-- statement:
--   The Dual Pos construction uses the pr zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermFramePairSplitTermNearReferenceBySkew.lean#L131-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermFramePairSplitTermNearReferenceBySkew.lean#L131-L133

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_b0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModulesStatement
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairSplitTermNearReferenceBySkew
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.DualPos
variable {R K V : Type} [CommRing R] [Field K] [StarRing K] [Algebra R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V]

theorem GlobalTheory.DegCnt.DualPos.pr_zero (H : HermSpace K V) {J : Type} [Fintype J] (e f : J → V) {v : V} (hv : ∀ b, H.B v (e b) = 0) :
    pr H e f v = 0 := by sorry
