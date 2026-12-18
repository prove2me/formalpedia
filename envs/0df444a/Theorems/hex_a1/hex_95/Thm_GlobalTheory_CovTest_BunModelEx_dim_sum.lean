-- Prove2me | Theorems.hex_a1.hex_95.Thm_GlobalTheory_CovTest_BunModelEx_dim_sum
-- name    : GlobalTheory.CovTest.BunModelEx.dim_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T02:36:35.80972+00:00
-- url     : https://prove2.me/theorems/a1951a3d-d623-5945-925f-ad0099d51215
-- title:
--   Bun Model Ex: dim sum
-- statement:
--   The Bun Model Ex construction uses the dim sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BundleStatementOfPrismatic.lean#L26-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BundleStatementOfPrismatic.lean#L26-L37

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_19.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleExistsArithmeticVarietyAltBis
import Definitions.hex_3a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalMetrizedBundleFlagPullbackStatement
import Definitions.hex_f5.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleStatementOfPrismatic
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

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

theorem GlobalTheory.CovTest.BunModelEx.dim_sum {D : D7} (O : Setup D) (c : O.s.Comp) :
    dimGr D.what₂.Tau O.N O.j + ∑ a : D.what₂.Tau × Bool, rkB D.what₂.Tau O.N O.j a * (rkB D.what₂.Tau O.N O.j a - 1) / 2 =
      (O.var c).dim := by sorry
