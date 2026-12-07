-- Prove2me | Theorems.hex_d5.hex_14.Thm_GlobalTheory_CompanionTheory_RatioBase_euler
-- name    : GlobalTheory.CompanionTheory.RatioBase.euler
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:05:25.958563+00:00
-- url     : https://prove2.me/theorems/d514156a-8cd8-5c1b-844f-ac29ec162ec7
-- title:
--   Ratio Base: euler
-- statement:
--   The Ratio Base construction uses the euler property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L656-L697
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L656-L697

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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
variable {S : Finset (HeightOneSpectrum (𝓞 F))} {G : Ainf F → ℝ} {g : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ}
  {e : HeightOneSpectrum (𝓞 F) → ℝ}

theorem GlobalTheory.CompanionTheory.RatioBase.euler (hG : Continuous G) (hG0 : ∀ y, 0 ≤ G y) (hg : ∀ v ∈ S, Continuous (g v)) (hg0 : ∀ v y, 0 ≤ g v y)
    (he : ∀ v, e v = 1 ∨ e v = -1) {s : ℝ} (hs : 1 < s) (hfin : zi (PositivityTheory.Rg.Base1.pure S G g fun v => rv v 0) s ≠ ⊤) :
    ENNReal.ofReal (∏' v : {v // v ∉ S}, (1 - e v.1 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-s))) *
        zi (PositivityTheory.Rg.Base1.pure S G g fun v => rv v (e v)) s = zi (PositivityTheory.Rg.Base1.pure S G g fun v => rv v 0) s := by sorry
