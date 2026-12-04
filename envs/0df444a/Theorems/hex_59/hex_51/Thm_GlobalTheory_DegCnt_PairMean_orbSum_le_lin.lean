-- Prove2me | Theorems.hex_59.hex_51.Thm_GlobalTheory_DegCnt_PairMean_orbSum_le_lin
-- name    : GlobalTheory.DegCnt.PairMean.orbSum_le_lin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:33:29.480952+00:00
-- url     : https://prove2.me/theorems/59511435-73ab-50e2-92af-5b9c3d78b942
-- title:
--   Pair Mean: orb Sum le lin
-- statement:
--   The Pair Mean construction uses the orb Sum le lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiscNResNeZero.lean#L228-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiscNResNeZero.lean#L228-L236

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_e7.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanPrimitiveSublatticesGenusDefiniteLatticeStatement
import Definitions.hex_0d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairsIsometryNoFixedVectorCountBoundStatement
import Definitions.hex_8a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountIsometryPairsWithGivenFixedSpaceStatement
import Definitions.hex_20.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianGenusMassEqOrbitStabilizerMassStatement
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_29.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootDiscrGeThreeHalvesOfIsTotallyComplex
import Definitions.hex_d0.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscNResNeZero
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
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.PairMean

theorem GlobalTheory.DegCnt.PairMean.orbSum_le_lin {G α ι : Type} [Group G] [MulAction G α] (X : Set α) (N : α → ℝ≥0∞) (c : ℝ≥0∞)
    (I : Finset ι) (M : ι → α → ℝ≥0∞) (B : ι → ℝ≥0∞) (h : ∀ a ∈ X, N a ≤ c + ∑ i ∈ I, M i a * B i) :
    GlobalTheory.Mass.orbSum G X N ≤ GlobalTheory.Mass.orbMass G X * c + ∑ i ∈ I, GlobalTheory.Mass.orbSum G X (M i) * B i := by sorry
