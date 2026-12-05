-- Prove2me | Theorems.hex_8f.hex_af.Thm_Kyprianou_Ch08_StageB_sup_impulse_reserve_in_stage
-- name    : Kyprianou.Ch08.StageB.sup_impulse_reserve_in_stage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:06:21.313763+00:00
-- url     : https://prove2.me/theorems/8faf0f99-c86f-5903-b921-e349ee38a72a
-- title:
--   Exact impulse reserve between consecutive paid records
-- statement:
--   Between the nth and the next strict grid passage, the actual impulse reserve is unreflected surplus minus exactly n grid payments. The first stage uses zero payments.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal

theorem Kyprianou.Ch08.StageB.sup_impulse_reserve_in_stage {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (w : Ω)
    (x a d : ℝ) (hd : 0 < d) (t : ℝ≥0) (n : ℕ)
    (hlo : n = 0 ∨ tauPlus X (x + (n : ℝ) * d) w ≤ (t : WithTop ℝ≥0))
    (hhi : (t : WithTop ℝ≥0) < tauPlus X (x + ((n + 1 : ℕ) : ℝ) * d) w) :
    supImpulseReserve X x a d t w = a - x + X t w - (n : ℝ) * d := by sorry
