-- Prove2me | Theorems.hex_c6.hex_2b.Thm_GlobalTheory_CompanionTheory_RatioBase_rv_rec
-- name    : GlobalTheory.CompanionTheory.RatioBase.rv_rec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:05:32.240491+00:00
-- url     : https://prove2.me/theorems/c62b72cd-2ad4-5f0b-afec-c229f2abeb09
-- title:
--   Ratio Base: rv rec
-- statement:
--   The Ratio Base construction uses the rv rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L188-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L188-L197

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
open Classical

theorem GlobalTheory.CompanionTheory.RatioBase.rv_rec {v : HeightOneSpectrum (𝓞 F)} {u : (Fv F v)ˣ} (hu : Valued.v (u : Fv F v) = WithZero.exp (1 : ℤ))
    (e : ℝ) (s : Fv F v) : rv v e s = rv v 0 s + e * rv v e ((u : Fv F v) * s) := by sorry
