-- Prove2me | Theorems.hex_9a.hex_e2.Thm_CTT_turing_iff_partrec
-- name    : CTT.turing_iff_partrec
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T17:10:32.937104+00:00
-- url     : https://prove2.me/theorems/9ae2158e-aa75-57b4-8ca2-f620564aed43
-- title:
--   Milestone 1: Turing machines and partial recursive functions compute the same partial functions
-- statement:
--   **Milestone 1.** For every $f : \mathbb{N} \rightharpoonup \mathbb{N}$: `CTT.TuringComputable f` if and only if `Nat.Partrec f`.
--
--   The first bridge of the Church–Turing analysis. Backward direction (classical, Turing 1936): each partial recursive construction is implementable by a TM2 machine — Mathlib's `PartrecToTM2` (`tr_eval`) already compiles `Nat.Partrec.Code` programs to a TM2 machine, leaving an encoding translation to our unary `Bool` tapes. Forward direction (Kleene 1936 / Turing 1936–37): a TM-computable partial function is partial recursive, via a universal machine whose step map is primitive recursive on codes. Both directions are unproved formalization targets here (`sorry`).
-- source:
--   Classical (Turing 1936; Kleene 1936); the backward direction is prepared in Mathlib by PartrecToTM2. A. M. Turing, "On computable numbers, with an application to the Entscheidungsproblem", Proceedings of the London Mathematical Society s2-42 (1936), 230-265, https://doi.org/10.1112/plms/s2-42.1.230. S. C. Kleene, "General recursive functions of natural numbers", Mathematische Annalen 112 (1936), 727-742, https://doi.org/10.1007/BF01565439; and Introduction to Metamathematics, North-Holland, 1952. Mathlib Community, Mathlib/Computability (Nat.Partrec, PartrecToTM2.tr_eval, Turing.FinTM2, TM2Outputs), https://github.com/leanprover-community/mathlib4/tree/master/Mathlib/Computability.

import Mathlib
import Definitions.hex_09.hex_48.Def_CTT_Turing

namespace CTT

/-- Turing computability and partial recursiveness agree on all partial
functions `ℕ →. ℕ`. -/
theorem turing_iff_partrec :
    ∀ f : ℕ →. ℕ, TuringComputable f ↔ Nat.Partrec f := by
  sorry

end CTT
