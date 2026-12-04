-- Prove2me | Theorems.hex_98.hex_06.Thm_GlobalTheory_DegCnt_OmCount_isLatMod_latLa
-- name    : GlobalTheory.DegCnt.OmCount.isLatMod_latLa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:46:05.633907+00:00
-- url     : https://prove2.me/theorems/98062468-cf1b-57d7-8c57-35c90d787cee
-- title:
--   Om Count: is Lat Mod lat La
-- statement:
--   The Om Count construction uses the is Lat Mod lat La property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermFramePairOmSumSameDatumLe.lean#L164-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermFramePairOmSumSameDatumLe.lean#L164-L177

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_72.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsStarStableIdealAbsorbingMinorsStatement
import Definitions.hex_97.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardLatticesNearReferenceLatticeLeStatement
import Definitions.hex_51.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardSublatticesDefiniteQuotientNormalFormLeStatement
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_53.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardUnimodularHermGluingsLeStatement
import Definitions.hex_64.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummaryStatement
import Definitions.hex_15.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonUnipotentStabiliserPreservesTermsAndDatumStatement
import Definitions.hex_4a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairInnerLatticesUnimodularPrimitiveStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_95.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairExistsUnipotentSplitLatticeStatement
import Definitions.hex_ff.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormExistsConjNearReferenceStatement
import Definitions.hex_72.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelIndexNeZero
import Definitions.hex_c9.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitTermWeightLeNearReferenceLatticeStatement
import Definitions.hex_3d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairOmSumSameDatumLe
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
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.OmCount
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}

theorem GlobalTheory.DegCnt.OmCount.isLatMod_latLa (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (N : NF H r) {g : ℕ} {Λ : Submodule (𝓞 K) V} (hg : 1 ≤ g)
    (hΛ : N.IsTerm g Λ) :
    IsLatMod (latLa N.F N.F' Λ (g : 𝓞 K)) (wSp N.F N.F') (II N.F N.F') := by sorry
