-- Prove2me | Theorems.hex_b3.hex_00.Thm_GlobalTheory_LineForm_ChernFibre_downP_expand
-- name    : GlobalTheory.LineForm.ChernFibre.downP_expand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:55:40.033743+00:00
-- url     : https://prove2.me/theorems/b300befc-d070-5206-9133-1e2d0f7a1899
-- title:
--   Chern Fibre: down P expand
-- statement:
--   The Chern Fibre construction uses the down P expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSumSmul.lean#L140-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSumSmul.lean#L140-L149

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_97.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullThirdStatement
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneousStatement
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_fe.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingBinomialSumEqPolynomialStatement
import Definitions.hex_39.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSumSmul
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem GlobalTheory.LineForm.ChernFibre.downP_expand {ι : Type} (s : Finset ι) (m : ι → ℕ) (W : ι → MvPolynomial (Fin 3) ℝ) :
    downP s m W = ∑ i ∈ s, ∑ j ∈ Finset.range (m i + 1), C ((-1) ^ j * ((m i).choose j : ℝ) / ((m i : ℝ) + j + 1)) *
      (aeval ![X 1 + X 2, X 3] (hs (m i + j)) * ((X 1 + X 2) ^ (m i - j) * aeval ![X 0, X 1, X 2] (W i))) := by sorry
