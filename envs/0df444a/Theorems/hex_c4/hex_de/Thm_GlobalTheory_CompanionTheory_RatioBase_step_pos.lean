-- Prove2me | Theorems.hex_c4.hex_de.Thm_GlobalTheory_CompanionTheory_RatioBase_step_pos
-- name    : GlobalTheory.CompanionTheory.RatioBase.step_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:05:52.402817+00:00
-- url     : https://prove2.me/theorems/c4dec028-ba56-5299-bc17-84209f49271c
-- title:
--   Ratio Base: step pos
-- statement:
--   The Ratio Base construction uses the step pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L436-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L436-L468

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
variable {S : Finset (HeightOneSpectrum (𝓞 F))} {G : Ainf F → ℝ} {g w W : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ}

theorem GlobalTheory.CompanionTheory.RatioBase.step_pos (hG : Continuous G) (hG0 : ∀ y, 0 ≤ G y) (hg : ∀ v ∈ S, Continuous (g v)) (hg0 : ∀ v y, 0 ≤ g v y)
    (hw : Good w) (hW : Good W) (x₀ : Off S) (h0 : w x₀.1 = rv x₀.1 0) (h1 : W x₀.1 = rv x₀.1 1)
    (hne : ∀ x : Off S, x ≠ x₀ → w x.1 = W x.1) (s : ℝ) :
    zi (PositivityTheory.Rg.Base1.pure S G g W) s =
      (∑' k : ℕ, ENNReal.ofReal ((Ideal.absNorm x₀.1.asIdeal : ℝ) ^ (-s)) ^ k) * zi (PositivityTheory.Rg.Base1.pure S G g w) s := by sorry
