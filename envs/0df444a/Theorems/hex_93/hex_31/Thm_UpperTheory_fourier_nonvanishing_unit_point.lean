-- Prove2me | Theorems.hex_93.hex_31.Thm_UpperTheory_fourier_nonvanishing_unit_point
-- name    : UpperTheory.fourier_nonvanishing_unit_point
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:23:06.764805+00:00
-- url     : https://prove2.me/theorems/9331a2d4-da2a-4d2e-85c2-6554670af5f6
-- title:
--   Upper Theory: fourier nonvanishing unit point
-- statement:
--   The Upper Theory construction uses the fourier nonvanishing unit point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FourierNonvanishingUnitPoint.lean#L30-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FourierNonvanishingUnitPoint.lean#L30-L69

import Mathlib
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
import Definitions.hex_f9.hex_8a.Def_Development_AutomorphicArithmetic_DivisorFrames_FourierNonvanishingUnitPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
open FourierTransform

theorem UpperTheory.fourier_nonvanishing_unit_point :
    ∀ {ι : Type} [Fintype ι] (φ : (ι → ℂ) → ℂ), Continuous φ → Integrable φ → φ ≠ 0 →
        ∃ y : ι → ℂ, (∀ w, y w ≠ 0) ∧ FT φ y ≠ 0 := by sorry
