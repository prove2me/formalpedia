-- Prove2me | Theorems.hex_bb.hex_bc.Thm_GlobalTheory_CompanionTheory_RatioBase_zi_one_ne_top
-- name    : GlobalTheory.CompanionTheory.RatioBase.zi_one_ne_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:06:01.163556+00:00
-- url     : https://prove2.me/theorems/bbbc7f51-6b99-582e-bf00-03d6c0217922
-- title:
--   Ratio Base: zi one ne top
-- statement:
--   The Ratio Base construction uses the zi one ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L603-L654
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L603-L654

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
variable {S : Finset (HeightOneSpectrum (𝓞 F))} {G : Ainf F → ℝ} {g : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ}
  {e : HeightOneSpectrum (𝓞 F) → ℝ}

theorem GlobalTheory.CompanionTheory.RatioBase.zi_one_ne_top (hG : Continuous G) (hG0 : ∀ y, 0 ≤ G y) (hg : ∀ v ∈ S, Continuous (g v)) (hg0 : ∀ v y, 0 ≤ g v y)
    {s : ℝ} (hs : 1 < s) (hfin : zi (PositivityTheory.Rg.Base1.pure S G g fun v => rv v 0) s ≠ ⊤) :
    zi (PositivityTheory.Rg.Base1.pure S G g fun v => rv v 1) s ≠ ⊤ := by sorry
