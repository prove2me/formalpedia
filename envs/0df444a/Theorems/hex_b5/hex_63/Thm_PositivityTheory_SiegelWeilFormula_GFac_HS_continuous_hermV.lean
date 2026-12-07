-- Prove2me | Theorems.hex_b5.hex_63.Thm_PositivityTheory_SiegelWeilFormula_GFac_HS_continuous_hermV
-- name    : PositivityTheory.SiegelWeilFormula.GFac.HS.continuous_hermV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:33:29.765796+00:00
-- url     : https://prove2.me/theorems/b56347d8-3791-537f-95a3-dc77229e8e88
-- title:
--   HS: continuous herm V
-- statement:
--   The HS construction uses the continuous herm V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerGlobalFactors/MapRestrictIntH.lean#L32-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerGlobalFactors/MapRestrictIntH.lean#L32-L56

import Definitions.hex_59.hex_4d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_SigmaFiniteOfMp
import Definitions.hex_cb.hex_fd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_MapRestrictIntH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.GFac PositivityTheory.SiegelWeilFormula.GFac.HS
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CompanionTheory.SiegelND.Coef (hermInf hermFin hermV latH intH hermMap)
open GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermSd
open scoped TensorProduct ENNReal NNReal Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.SiegelWeilFormula.GFac.HS.continuous_hermV (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (hermV σ v : HermR (Af F) σ n → HermR (Fv F v) σ n) := by sorry
