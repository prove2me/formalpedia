-- Prove2me | Theorems.hex_65.hex_f9.Thm_GlobalTheory_CompanionTheory_RgBaseCnt_fac_mult
-- name    : GlobalTheory.CompanionTheory.RgBaseCnt.fac_mult
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:43.07592+00:00
-- url     : https://prove2.me/theorems/65f9d89b-0138-5334-87a6-01674b719c19
-- title:
--   Rg Base Cnt: fac mult
-- statement:
--   The Rg Base Cnt construction uses the fac mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CountingFormulaOfComponents.lean#L170-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CountingFormulaOfComponents.lean#L170-L171

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_35.hex_11.Def_Development_WeilBound_CoreStatements_ThetaDilations_SdTransport
import Definitions.hex_98.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_SummableAbsNormRpow
import Definitions.hex_62.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountingFormulaOfComponents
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

theorem GlobalTheory.CompanionTheory.RgBaseCnt.fac_mult {s : ℝ} (hs : 1 < s) : Multipliable (fac E s : HeightOneSpectrum (𝓞 F) → ℝ) := by sorry
