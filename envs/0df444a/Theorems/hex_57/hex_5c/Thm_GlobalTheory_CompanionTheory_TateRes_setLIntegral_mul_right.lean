-- Prove2me | Theorems.hex_57.hex_5c.Thm_GlobalTheory_CompanionTheory_TateRes_setLIntegral_mul_right
-- name    : GlobalTheory.CompanionTheory.TateRes.setLIntegral_mul_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:08:25.835123+00:00
-- url     : https://prove2.me/theorems/575c7e81-4185-5998-8472-4950538b2cd9
-- title:
--   Tate Res: set LIntegral mul right
-- statement:
--   The Tate Res construction uses the set LIntegral mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L38-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L38-L55

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_17.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralFormula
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
open NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global GroundTheory.Global.IdeleGroup PositivityTheory.Rg.Base1
open scoped ENNReal NNReal NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateRes
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.TateRes.setLIntegral_mul_right (g : normOneSubgroup F → ℝ≥0∞)
    (hg : ∀ (ξ : Fˣ) u, g (diagonalToNormOne F ξ * u) = g u) (b : normOneSubgroup F) :
    ∫⁻ u in normOneFundamentalDomain F, g (u * b) ∂normOneMeasure F =
      ∫⁻ u in normOneFundamentalDomain F, g u ∂normOneMeasure F := by sorry
