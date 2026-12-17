-- Prove2me | Theorems.hex_92.hex_6c.Thm_P2M_GlobalTheory_LineForm_ChernFibre_aeval_aeval__b9749fb4f00f
-- name    : P2M_GlobalTheory_LineForm_ChernFibre_aeval_aeval__b9749fb4f00f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:08:06.211203+00:00
-- url     : https://prove2.me/theorems/926c1174-2d79-56c7-acb7-8474c6ef1474
-- title:
--   P2 M Global Theory Line Form Chern Fibre aeval aeval  b9749fb4f00f: P2 M Global Theory Line Form Chern Fibre aeval aeval  b9749fb4f00f
-- statement:
--   The P2 M Global Theory Line Form Chern Fibre aeval aeval  b9749fb4f00f construction uses the P2 M Global Theory Line Form Chern Fibre aeval aeval  b9749fb4f00f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSumSmul.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSumSmul.lean#L37-L39

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_97.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullThirdStatement
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneousStatement
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_fe.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingBinomialSumEqPolynomialStatement
import Definitions.hex_39.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSumSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.ChernFibre
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)

theorem P2M_GlobalTheory_LineForm_ChernFibre_aeval_aeval__b9749fb4f00f {S : Type} [CommRing S] [Algebra ℝ S] {ι κ : Type} (f : κ → S) (v : ι → MvPolynomial κ ℝ)
    (P : MvPolynomial ι ℝ) : aeval f (aeval v P) = aeval (fun i => aeval f (v i)) P := by sorry

alias «GlobalTheory».«LineForm».«ChernFibre».«aeval_aeval'» := P2M_GlobalTheory_LineForm_ChernFibre_aeval_aeval__b9749fb4f00f
