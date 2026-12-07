-- Prove2me | Theorems.hex_4d.hex_a1.Thm_GlobalTheory_CompanionTheory_RatioBase_rest_nonneg
-- name    : GlobalTheory.CompanionTheory.RatioBase.rest_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:05:43.895637+00:00
-- url     : https://prove2.me/theorems/4da11d5d-ec2c-5b05-b0af-c33f0f39f9ac
-- title:
--   Ratio Base: rest nonneg
-- statement:
--   The Ratio Base construction uses the rest nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L315-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L315-L318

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

theorem GlobalTheory.CompanionTheory.RatioBase.rest_nonneg {S : Finset (HeightOneSpectrum (𝓞 F))} {G : Ainf F → ℝ} {g w : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ}
    (hG : ∀ y, 0 ≤ G y) (hg : ∀ v y, 0 ≤ g v y) (hw : Good w) (x₀ : Off S) (a : (AF F)ˣ) : 0 ≤ rest S G g w x₀ a := by sorry
