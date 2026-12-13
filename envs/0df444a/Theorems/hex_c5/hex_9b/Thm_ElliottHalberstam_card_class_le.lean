-- Prove2me | Theorems.hex_c5.hex_9b.Thm_ElliottHalberstam_card_class_le
-- name    : ElliottHalberstam.card_class_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:50:54.262575+00:00
-- url     : https://prove2.me/theorems/c59b76d4-d5e8-5d3c-bf06-ef75d4fe6123
-- title:
--   A residue class contains at most n/q + 1 of 1, …, n
-- statement:
--   For $n, q \in \mathbb{N}$ and $a \in \mathbb{Z}/q\mathbb{Z}$,
--   $$\#\{1 \le m \le n : m \equiv a \pmod q\} \le \lfloor n/q\rfloor + 1 .$$
--
--   _Role:_ the trivial count behind the trivial bounds for the error terms.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Equivalence.lean#L25-L40

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.card_class_le (n : ℕ) {q : ℕ} (a : ZMod q) :
    #{m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} ≤ n / q + 1 := by sorry
