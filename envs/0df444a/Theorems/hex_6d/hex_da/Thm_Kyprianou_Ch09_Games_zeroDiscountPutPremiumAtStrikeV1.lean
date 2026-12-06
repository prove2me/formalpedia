-- Prove2me | Theorems.hex_6d.hex_da.Thm_Kyprianou_Ch09_Games_zeroDiscountPutPremiumAtStrikeV1
-- name    : Kyprianou.Ch09.Games.zeroDiscountPutPremiumAtStrikeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:53:27.56468+00:00
-- url     : https://prove2.me/theorems/6dda540a-eff9-51f8-9f94-63f73a00d8c7
-- title:
--   The zero-discount put premium is largest at the strike
-- statement:
--   For the nonincreasing put candidate at the McKean barrier, the maximal premium over immediate exercise is its value at the strike.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame

set_option autoImplicit false
open Set MeasureTheory
open Kyprianou.Ch09.B1

/-- The high-regime American put premium is largest at the strike. The
nonincreasing candidate is supplied by its independent American-put identity. -/

theorem Kyprianou.Ch09.Games.zeroDiscountPutPremiumAtStrikeV1 (K p r : ℝ) (W ψ : ℝ → ℝ)
    (hK : 0 < K) (hp : 0 < p) (hpr : p ≤ r)
    (hW : IsScale ψ 0 W)
    (hAnti : Antitone (fun x : ℝ => putGameCandidate K r
      (gameLowerBarrier K p r) x W)) :
    let critical := gameCriticalPenalty K p r W
    0 ≤ critical ∧ ∀ x : ℝ, putGameCandidate K r (gameLowerBarrier K p r) x W ≤
      putGain K x + critical := by sorry
