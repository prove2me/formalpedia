-- Prove2me | Theorems.hex_8c.hex_3f.Thm_P2M_GlobalTheory_LogSinElim_evalF_sub__69586c74976b
-- name    : P2M_GlobalTheory_LogSinElim_evalF_sub__69586c74976b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:07:24.414507+00:00
-- url     : https://prove2.me/theorems/8c3f7058-deec-531a-8940-255b5ed20ec9
-- title:
--   P2 M Global Theory Log Sin Elim eval F sub  69586c74976b: P2 M Global Theory Log Sin Elim eval F sub  69586c74976b
-- statement:
--   The P2 M Global Theory Log Sin Elim eval F sub  69586c74976b construction uses the P2 M Global Theory Log Sin Elim eval F sub  69586c74976b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernIntegralPullFirst.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernIntegralPullFirst.lean#L33-L35

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneousStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullFourthStatement
import Definitions.hex_83.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullFifthStatement
import Definitions.hex_97.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullThirdStatement
import Definitions.hex_41.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullFirst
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
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
open GlobalTheory GlobalTheory.LogSinElim
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n) {ι : Type} (w : ι → A.Pt → Ev n)

theorem P2M_GlobalTheory_LogSinElim_evalF_sub__69586c74976b (P Q : MvPolynomial ι ℝ) : evalF A w (P - Q) = evalF A w P - evalF A w Q := by sorry

alias «GlobalTheory».«LogSinElim».«evalF_sub'» := P2M_GlobalTheory_LogSinElim_evalF_sub__69586c74976b
