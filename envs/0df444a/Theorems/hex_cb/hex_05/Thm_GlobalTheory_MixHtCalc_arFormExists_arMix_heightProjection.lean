-- Prove2me | Theorems.hex_cb.hex_05.Thm_GlobalTheory_MixHtCalc_arFormExists_arMix_heightProjection
-- name    : GlobalTheory.MixHtCalc.arFormExists_arMix_heightProjection
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T16:03:14.970682+00:00
-- url     : https://prove2.me/theorems/cb05b2ea-5399-5423-be2f-e4f0664180d5
-- title:
--   Mix Ht Calc: ar Form Exists ar Mix height Projection
-- statement:
--   The Mix Ht Calc construction uses the ar Form Exists ar Mix height Projection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithIntersectionFormsOfArchimedeanStatements.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithIntersectionFormsOfArchimedeanStatements.lean#L17-L24

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
import Definitions.hex_3e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedHeightOfArchimedeanIntegralsStatement
import Definitions.hex_d2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionNumberExistsOfMixedHeightsStatement
import Definitions.hex_bf.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArithHeightEqMixedHeightDiagonalStatement
import Definitions.hex_4e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithMixedInterInductiveOfMixedHeightsStatement
import Definitions.hex_07.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHeightProjectionFormulaEveryPointStatement
import Definitions.hex_ea.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionFormsOfArchimedeanStatements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
open GlobalTheory GlobalTheory.MixHtCalc

theorem GlobalTheory.MixHtCalc.arFormExists_arMix_heightProjection (hI : ArchInteg) (hR : ArchRecip) :
    GlobalTheory.Published.ArFormExists ∧ GlobalTheory.Published.ArMix ∧ GlobalTheory.Published.HeightProjection := by sorry
