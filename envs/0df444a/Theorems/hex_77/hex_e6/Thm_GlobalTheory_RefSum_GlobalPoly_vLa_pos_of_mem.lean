-- Prove2me | Theorems.hex_77.hex_e6.Thm_GlobalTheory_RefSum_GlobalPoly_vLa_pos_of_mem
-- name    : GlobalTheory.RefSum.GlobalPoly.vLa_pos_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:56:11.286796+00:00
-- url     : https://prove2.me/theorems/77e67c1e-9121-56f8-8b25-79eb7c040479
-- title:
--   Global Poly: v La pos of mem
-- statement:
--   The Global Poly construction uses the v La pos of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHarmonicPolynomialLocalDepthBetween.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHarmonicPolynomialLocalDepthBetween.lean#L18-L27

import Mathlib
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PolyBetween
import Definitions.hex_ab.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LocalValuationColumns
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValuationLowerBoundHostFieldAllPlaces
import Definitions.hex_3e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnPolynomialLocalDepthEqPlaceDepthStatement
import Definitions.hex_b2.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalHarmonicCongrColumnPolynomialStatement
import Definitions.hex_78.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalDepthStableUnderPrimePowPerturbationStatement
import Definitions.hex_5f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarmonicPolynomialLocalDepthBetween
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.PGsh
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.SlopeRec GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.RefSum GlobalTheory.FactorDepth GlobalTheory.CharDepth GlobalTheory.FGDepth GlobalTheory.PtTie GlobalTheory.PlaceInt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RefSum GlobalTheory.RefSum.GlobalPoly

theorem GlobalTheory.RefSum.GlobalPoly.vLa_pos_of_mem {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp0 : p ≠ 0)
    (hp : (p : 𝓞 K) ∈ v.asIdeal) : 0 < vLa v (p : K) := by sorry
