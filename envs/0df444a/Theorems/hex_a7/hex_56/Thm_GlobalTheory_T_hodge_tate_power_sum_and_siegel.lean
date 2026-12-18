-- Prove2me | Theorems.hex_a7.hex_56.Thm_GlobalTheory_T_hodge_tate_power_sum_and_siegel
-- name    : GlobalTheory.T.hodge_tate_power_sum_and_siegel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T07:02:28.79216+00:00
-- url     : https://prove2.me/theorems/a75694f8-574e-58ab-8827-ae29c8fef8b2
-- title:
--   T: hodge tate power sum and siegel
-- statement:
--   The T construction uses the hodge tate power sum and siegel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTatePowerSumAndSiegelStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTatePowerSumAndSiegelStatement.lean#L11-L12

import Mathlib
import Definitions.hex_9d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePowerSumAndSiegel
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ae.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePowerSumAndSiegelStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hodge_tate_power_sum_and_siegel : Hypotheses2 → HypothesesH → RegularAlteration → ScholzeWeinsteinB → OnObj fun _ O _ _ _ _ => PrimeLocalSplitCondition O.Y ∧ SiegRead O.Y := by sorry
