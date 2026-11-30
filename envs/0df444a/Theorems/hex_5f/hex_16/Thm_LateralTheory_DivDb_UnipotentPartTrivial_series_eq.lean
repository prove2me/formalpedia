-- Prove2me | Theorems.hex_5f.hex_16.Thm_LateralTheory_DivDb_UnipotentPartTrivial_series_eq
-- name    : LateralTheory.DivDb.UnipotentPartTrivial.series_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:47:41.780759+00:00
-- url     : https://prove2.me/theorems/5f168142-cdd0-5a06-acd5-d5f9639abdd8
-- title:
--   Unipotent Part Trivial: series eq
-- statement:
--   The Unipotent Part Trivial construction uses the series eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnipotentPartTrivial.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnipotentPartTrivial.lean#L12-L22

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_10.hex_56.Def_Development_EtaleCohomology_DivisorCycles_UnipotentPartTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.UnipotentPartTrivial
open LateralTheory.DivDb

theorem LateralTheory.DivDb.UnipotentPartTrivial.series_eq {C : Type} [Field C] {N : ℕ} (E : Mat C N) (h : E * E = 0) (p : Fin N × Fin N) :
    PowerSeries.mk (fun k => ((k.factorial : C)⁻¹ • E ^ k) p.1 p.2)
      = ((Polynomial.C ((1 : Mat C N) p.1 p.2) + Polynomial.X * Polynomial.C (E p.1 p.2) : Polynomial C) :
          PowerSeries C) := by sorry
