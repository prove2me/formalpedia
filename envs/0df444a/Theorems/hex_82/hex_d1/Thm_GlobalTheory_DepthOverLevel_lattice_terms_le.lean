-- Prove2me | Theorems.hex_82.hex_d1.Thm_GlobalTheory_DepthOverLevel_lattice_terms_le
-- name    : GlobalTheory.DepthOverLevel.lattice_terms_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:35:48.255017+00:00
-- url     : https://prove2.me/theorems/82d1ccaa-6b02-5fdb-99a8-61cac0e8ecd0
-- title:
--   Depth Over Level: lattice terms le
-- statement:
--   The Depth Over Level construction uses the lattice terms le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ThetaLatticeDepthLeAtPlacesOverLevel.lean#L40-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ThetaLatticeDepthLeAtPlacesOverLevel.lean#L40-L58

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_e7.hex_49.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RPfVal
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
import Definitions.hex_38.hex_a7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConjugateMinimaInstance
import Definitions.hex_97.hex_a3.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GramSpace
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_56.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_Adm3OfExtension
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_b0.hex_cc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroSplitOfLocalAndSum
import Definitions.hex_63.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarRingExtOfStar
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_b7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaGeneratorsLeastValueOverLevelPrimeStatement
import Definitions.hex_49.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsProductDataCopiesTrivialisationValuation
import Definitions.hex_3a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HalfPrincipalAndSplit
import Definitions.hex_9b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitsInLevelPrime
import Definitions.hex_3a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightOnDatum
import Definitions.hex_ab.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EmbEqOfInPsi
import Definitions.hex_05.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaDepthLeScaledRuleValue
import Definitions.hex_80.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsShortBasisUniformizationLattice
import Definitions.hex_84.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniformisedModelIntegralChartAtPointStatement
import Definitions.hex_8d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaLatticeDepthLeAtPlacesOverLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps.EtaleWeightGaps
open GlobalTheory.PtTie
open GlobalTheory GlobalTheory.DepthOverLevel

theorem GlobalTheory.DepthOverLevel.lattice_terms_le (R N φ Φ e n n₁ r Dg g c : ℝ) (hR : 0 < R) (hN : 0 < N) (he : 0 < e) (hΦ : 0 ≤ Φ)
    (hΦe : Φ ≤ e * (R * N ^ 3 * φ)) (hn0 : 0 ≤ n₁) (hn : n₁ ≤ n) (hr0 : 0 ≤ r) (hr : r ≤ N) (hD : 1 ≤ Dg) (hg : 0 < g)
    (hc : R * (N ^ 4 * n + 2 * N ^ 3) * Dg ^ 2 / g ≤ c) :
    (n₁ * r * Φ / (4 * g) + 2 * Dg ^ 2 * Φ / g) / e ≤ c * φ := by sorry
