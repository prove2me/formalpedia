-- Prove2me | Theorems.hex_94.hex_c5.Thm_UpperTheory_Reformulated_B_SumOverPlacesFibre_sum_fibre_place
-- name    : UpperTheory.Reformulated.B.SumOverPlacesFibre.sum_fibre_place
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:57.059667+00:00
-- url     : https://prove2.me/theorems/94c5210c-9783-44cd-ac49-c3b289e36e3e
-- title:
--   Sum Over Places Fibre: sum fibre place
-- statement:
--   The Sum Over Places Fibre construction uses the sum fibre place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SumOverPlacesFibre.lean#L5-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SumOverPlacesFibre.lean#L5-L32

import Mathlib
import Definitions.hex_c3.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SumOverPlacesFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical

theorem UpperTheory.Reformulated.B.SumOverPlacesFibre.sum_fibre_place :
    ∀ (F : Type) [inst : Field F]
    [inst_1 : NumberField F] [NumberField.IsTotallyComplex F] (x : F) (v : NumberField.InfinitePlace F),
    ∑ φ : F →+* ℂ with NumberField.InfinitePlace.mk φ = v, (φ : F → ℂ) x =
      (↑((2 : ℝ) * ((v.embedding : F → ℂ) x).re) : ℂ) := by sorry
