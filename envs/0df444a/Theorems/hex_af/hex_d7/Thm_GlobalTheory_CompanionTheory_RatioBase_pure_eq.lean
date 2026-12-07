-- Prove2me | Theorems.hex_af.hex_d7.Thm_GlobalTheory_CompanionTheory_RatioBase_pure_eq
-- name    : GlobalTheory.CompanionTheory.RatioBase.pure_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:05:50.897183+00:00
-- url     : https://prove2.me/theorems/afd7ab36-c949-5549-a2fb-0ed7b70b171b
-- title:
--   Ratio Base: pure eq
-- statement:
--   The Ratio Base construction uses the pure eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L307-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L307-L313

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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

theorem GlobalTheory.CompanionTheory.RatioBase.pure_eq {S : Finset (HeightOneSpectrum (𝓞 F))} {G : Ainf F → ℝ} {g w : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ}
    (hw : Good w) (x₀ : Off S) (a : (AF F)ˣ) :
    PositivityTheory.Rg.Base1.pure S G g w a = ENNReal.ofReal (rest S G g w x₀ a * w x₀.1 ((a : AF F).2 x₀.1)) := by sorry
