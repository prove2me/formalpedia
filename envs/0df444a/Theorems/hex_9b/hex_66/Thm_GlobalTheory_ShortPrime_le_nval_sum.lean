-- Prove2me | Theorems.hex_9b.hex_66.Thm_GlobalTheory_ShortPrime_le_nval_sum
-- name    : GlobalTheory.ShortPrime.le_nval_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:04:02.248721+00:00
-- url     : https://prove2.me/theorems/9b660664-6417-529e-b6f0-b7b92c835e84
-- title:
--   Short Prime: le nval sum
-- statement:
--   The Short Prime construction uses the le nval sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ShortValueBoundOfCoprime.lean#L81-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ShortValueBoundOfCoprime.lean#L81-L89

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_79.hex_0a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIdem
import Definitions.hex_70.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ChartValJ
import Definitions.hex_67.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TorsionIsotropicCommutatorPairing
import Definitions.hex_30.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsAdaptedSimilitudeDataAtPrimeStatement
import Definitions.hex_47.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueChainRuleNormalizedPullbackStatement
import Definitions.hex_98.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumHvPrimaryKernelStatement
import Definitions.hex_a3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CardPrimaryTorsionTuplesKilledByMatrixStatement
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
import Definitions.hex_e2.hex_38.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslateMulOfCoprimeOrdersStatement
import Definitions.hex_79.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueSymmetricTranslateOddLevel
import Definitions.hex_c1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueNormalisedPullbackRationalNorm
import Definitions.hex_34.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NormalisedPullbackCommutesSymmetricTranslations
import Definitions.hex_22.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MemRangeOfIsIntegral
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Definitions.hex_87.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsotropicGroupPrimaryDecompositionStatement
import Definitions.hex_8c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_InZhIffKillsAdapted
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_58.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortValueBoundOfCoprime
import Theorems.hex_11.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_le_nval_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
set_option autoImplicit false
open GlobalTheory GlobalTheory.ShortPrime
variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]

theorem GlobalTheory.ShortPrime.le_nval_sum {J : Type} (s : Finset J) (e : ℕ) (r : EReal) (f : J → K) (h : ∀ i ∈ s, r ≤ nval V e (f i)) :
    r ≤ nval V e (∑ i ∈ s, f i) := by sorry
