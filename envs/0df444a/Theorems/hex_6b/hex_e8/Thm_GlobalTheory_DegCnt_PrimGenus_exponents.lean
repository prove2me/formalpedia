-- Prove2me | Theorems.hex_6b.hex_e8.Thm_GlobalTheory_DegCnt_PrimGenus_exponents
-- name    : GlobalTheory.DegCnt.PrimGenus.exponents
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:40:09.406436+00:00
-- url     : https://prove2.me/theorems/6be8af1b-58cb-501c-b39e-93e3ef00936a
-- title:
--   Prim Genus: exponents
-- statement:
--   The Prim Genus construction uses the exponents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeanPrimitiveSublatticesGenusDefiniteLattice.lean#L58-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeanPrimitiveSublatticesGenusDefiniteLattice.lean#L58-L69

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_02.hex_3c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassTelescope
import Definitions.hex_20.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianGenusMassEqOrbitStabilizerMassStatement
import Definitions.hex_64.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBoundedBasis
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CyclicDiscriminantLatticesFormOneGenusStatement
import Definitions.hex_ff.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassGenusCyclicDiscriminantSplitPrimeStatement
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimitiveSublatticeMeanCountBoundStatement
import Definitions.hex_24.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularHermitianMassMulLeMassStatement
import Definitions.hex_60.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisTail
import Definitions.hex_31.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanPrimitiveSublatticesGenusDefiniteLattice
import Theorems.hex_9d.hex_8c.Thm_GlobalTheory_Mass_PrimMean_exponents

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
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.PrimGenus

theorem GlobalTheory.DegCnt.PrimGenus.exponents (n D k s l : ℝ) (hn : 1 ≤ n) (hD : 1 ≤ D) (hs : 0 ≤ s) :
    n ^ ((k - s) / 2) * (n * D) ^ ((9 * s + 8 + 4 * l) / 2) ≤
      D ^ ((k - 1) / 2) * ((n / D) ^ (k / 2) * (n * D) ^ (5 * s + 5 + 2 * (1 + l))) := by sorry
