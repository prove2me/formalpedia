-- Prove2me | Theorems.hex_61.hex_46.Thm_GlobalTheory_GrassTop_RelVanish_numLin_of_chernRoots_eq_zero
-- name    : GlobalTheory.GrassTop.RelVanish.numLin_of_chernRoots_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:31:28.770481+00:00
-- url     : https://prove2.me/theorems/614622aa-201d-5f3f-bfc6-6c43cab81d06
-- title:
--   Rel Vanish: num Lin of chern Roots eq zero
-- statement:
--   The Rel Vanish construction uses the num Lin of chern Roots eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannProductIntegralEqZeroOfMemRelIdeal.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannProductIntegralEqZeroOfMemRelIdeal.lean#L25-L27

import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_01.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagMapChernRootsX
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_28.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductIntegralEqZeroOfMemRelIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical
open GlobalTheory GlobalTheory.GrassTop GlobalTheory.GrassTop.RelVanish
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.GrassTop.RelVanish.numLin_of_chernRoots_eq_zero (H : Host E) (Dw : Datum H) (g : MvPolynomial ((E →+* ℂ) × ℕ) ℝ)
    (hg : chernRoots Dw.mult g = 0) (a : MvPolynomial ((E →+* ℂ) × ℕ) ℝ) : numLin H Dw (g * a) = 0 := by sorry
