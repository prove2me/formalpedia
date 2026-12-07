-- Prove2me | Theorems.hex_9f.hex_d2.Thm_GlobalTheory_CompanionTheory_RatioBase_step
-- name    : GlobalTheory.CompanionTheory.RatioBase.step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:06:39.711688+00:00
-- url     : https://prove2.me/theorems/9fd2bd6a-cbae-5a25-a02b-e1a083ff6b6b
-- title:
--   Ratio Base: step
-- statement:
--   The Ratio Base construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L476-L489
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L476-L489

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_8a.hex_d4.Thm_GlobalTheory_HaarLatticeScale_step
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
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

theorem GlobalTheory.CompanionTheory.RatioBase.step (hG : Continuous G) (hG0 : ∀ y, 0 ≤ G y) (hg : ∀ v ∈ S, Continuous (g v)) (hg0 : ∀ v y, 0 ≤ g v y)
    (hw : Good w) (hW : Good W) (x₀ : Off S) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (h0 : w x₀.1 = rv x₀.1 0) (h1 : W x₀.1 = rv x₀.1 ε)
    (hne : ∀ x : Off S, x ≠ x₀ → w x.1 = W x.1) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (1 - ε * (Ideal.absNorm x₀.1.asIdeal : ℝ) ^ (-s)) * zi (PositivityTheory.Rg.Base1.pure S G g W) s =
      zi (PositivityTheory.Rg.Base1.pure S G g w) s := by sorry
