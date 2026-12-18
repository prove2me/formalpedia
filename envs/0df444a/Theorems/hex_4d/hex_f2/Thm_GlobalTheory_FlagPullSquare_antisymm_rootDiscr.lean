-- Prove2me | Theorems.hex_4d.hex_f2.Thm_GlobalTheory_FlagPullSquare_antisymm_rootDiscr
-- name    : GlobalTheory.FlagPullSquare.antisymm_rootDiscr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:38:17.841484+00:00
-- url     : https://prove2.me/theorems/4df291e2-b859-50d2-8595-5dba69981ab6
-- title:
--   Flag Pull Square: antisymm root Discr
-- statement:
--   The Flag Pull Square construction uses the antisymm root Discr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundlePullbackMetricFlagsCompat.lean#L40-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundlePullbackMetricFlagsCompat.lean#L40-L56

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_74.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleMetricSetupStatement
import Definitions.hex_0a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSmoothRelativeDimensionStatement
import Definitions.hex_40.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrullDimSmoothSurjectiveTotal
import Definitions.hex_16.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleProjectionSurjective
import Definitions.hex_9a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRelativeTangentTopChernRenameBlockPerm
import Definitions.hex_55.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePullbackMetricFlagsCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.FlagPullSquare

theorem GlobalTheory.FlagPullSquare.antisymm_rootDiscr {ι : Type} [Fintype ι] (r : ι → ℕ) :
    GlobalTheory.GoodMetric.antisymm (GlobalTheory.GoodMetric.rootDiscr r) =
      (∏ a, ((r a).factorial : ℝ)) • GlobalTheory.GoodMetric.rootDiscr r := by sorry
