-- Prove2me | Theorems.hex_9c.hex_35.Thm_GlobalTheory_CompanionTheory_RgBaseCnt_lam_tendsto
-- name    : GlobalTheory.CompanionTheory.RgBaseCnt.lam_tendsto
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:37:38.045083+00:00
-- url     : https://prove2.me/theorems/9c35b656-3e58-51f0-9dbb-2fb30f29acff
-- title:
--   Rg Base Cnt: lam tendsto
-- statement:
--   The Rg Base Cnt construction uses the lam tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CountingFormulaOfComponents.lean#L195-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CountingFormulaOfComponents.lean#L195-L240

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_35.hex_11.Def_Development_WeilBound_CoreStatements_ThetaDilations_SdTransport
import Definitions.hex_98.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_SummableAbsNormRpow
import Definitions.hex_62.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountingFormulaOfComponents
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.SiegelWeilFormula.Densx PositivityTheory.Rg.Base1
open scoped TensorProduct ENNReal NNReal Matrix Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgBaseCnt
variable {F : Type} [Field F] [NumberField F] (E : Type) [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.RgBaseCnt.lam_tendsto (S : Finset (HeightOneSpectrum (𝓞 F))) {Λ : ℂ} (h : IsLamLim F E Λ) :
    Λ.im = 0 ∧ 0 ≤ Λ.re ∧ Tendsto (fun s : ℝ => ENNReal.ofReal
      (∏' v : {v // v ∉ S}, (1 - eR E v.1 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-s)))) (𝓝[>] 1)
      (𝓝 (ENNReal.ofReal Λ.re * ∏ v ∈ S, (cfac E v : ℝ≥0∞))) := by sorry
