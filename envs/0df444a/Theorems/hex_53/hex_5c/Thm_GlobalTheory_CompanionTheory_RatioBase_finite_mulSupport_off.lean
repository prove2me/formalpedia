-- Prove2me | Theorems.hex_53.hex_5c.Thm_GlobalTheory_CompanionTheory_RatioBase_finite_mulSupport_off
-- name    : GlobalTheory.CompanionTheory.RatioBase.finite_mulSupport_off
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:05:00.477051+00:00
-- url     : https://prove2.me/theorems/535c09da-35df-5a4b-82dc-0d574e55cd70
-- title:
--   Ratio Base: finite mul Support off
-- statement:
--   The Ratio Base construction uses the finite mul Support off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L299-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L299-L305

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatioBase
variable {F : Type} [Field F] [NumberField F]
attribute [-instance] HeckeCharacterZeroLocus.SiegelWeilU.measAF

theorem GlobalTheory.CompanionTheory.RatioBase.finite_mulSupport_off {w : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ} (hw : Good w) (a : (AF F)ˣ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (Function.mulSupport fun x : Off S => w x.1 ((a : AF F).2 x.1)).Finite := by sorry
