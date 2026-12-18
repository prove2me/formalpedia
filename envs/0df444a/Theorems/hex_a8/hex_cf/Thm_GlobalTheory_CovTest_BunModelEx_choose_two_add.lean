-- Prove2me | Theorems.hex_a8.hex_cf.Thm_GlobalTheory_CovTest_BunModelEx_choose_two_add
-- name    : GlobalTheory.CovTest.BunModelEx.choose_two_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T02:35:23.615943+00:00
-- url     : https://prove2.me/theorems/a8cf1895-1e83-55ac-b0b6-b349aa3c8c9b
-- title:
--   Bun Model Ex: choose two add
-- statement:
--   The Bun Model Ex construction uses the choose two add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BundleStatementOfPrismatic.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BundleStatementOfPrismatic.lean#L19-L24

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_19.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleExistsArithmeticVarietyAltBis
import Definitions.hex_3a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalMetrizedBundleFlagPullbackStatement
import Definitions.hex_f5.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleStatementOfPrismatic
import Theorems.hex_ca.hex_04.Thm_GlobalTheory_FlagBlockDim_choose_two_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt
open GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB
open scoped Classical
open GlobalTheory GlobalTheory.CovTest GlobalTheory.CovTest.BunModelEx

theorem GlobalTheory.CovTest.BunModelEx.choose_two_add (j : ℕ) : ∀ m : ℕ, (j + m).choose 2 = j.choose 2 + m.choose 2 + j * m
  := by sorry
