-- Prove2me | Theorems.hex_bc.hex_0e.Thm_GlobalTheory_DegCnt_MidLayer_invVol_le_prod
-- name    : GlobalTheory.DegCnt.MidLayer.invVol_le_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:46:05.080277+00:00
-- url     : https://prove2.me/theorems/bc0eb124-2a80-56ba-9168-a6adfe91e821
-- title:
--   Mid Layer: inv Vol le prod
-- statement:
--   The Mid Layer construction uses the inv Vol le prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarInvVolumeMiddleLayerEichlerLe.lean#L19-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarInvVolumeMiddleLayerEichlerLe.lean#L19-L148

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_b9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolEqInfMulSupAndMono
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormTerminalDeterminantStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_62.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnramStatement
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeMiddleLayerEichlerLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.MidLayer

theorem GlobalTheory.DegCnt.MidLayer.invVol_le_prod {G W ι : Type} [Group G] [AddCommGroup W] [LinearOrder ι] (f : ι → G → W)
    (P Q : ι → AddSubgroup W) (S : Finset ι) :
    ∀ R A B : Subgroup G, A ≤ R → B ≤ R →
      (∀ a ∈ S, ∀ s ∈ R, ∀ t ∈ R, f a (s * t) = f a s + f a t) →
      (∀ s ∈ R, (∀ a ∈ S, f a s = 0) → s ∈ A ∧ s ∈ B) →
      (∀ a ∈ S, ∀ s ∈ A, f a s ∈ P a) →
      (∀ a ∈ S, ∀ y ∈ Q a, ∃ s ∈ B, f a s = y ∧ ∀ b ∈ S, a < b → f b s = 0) →
      (∀ a ∈ S, (Q a).relIndex (P a) ≠ 0) →
      GlobalTheory.HL.invVol A B ≤ ∏ a ∈ S, ((Q a).relIndex (P a) : ℝ) := by sorry
