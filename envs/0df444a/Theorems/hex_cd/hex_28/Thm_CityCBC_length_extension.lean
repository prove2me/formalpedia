-- Prove2me | Theorems.hex_cd.hex_28.Thm_CityCBC_length_extension
-- name    : CityCBC.length_extension
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:50:54.955398+00:00
-- url     : https://prove2.me/theorems/cd28b54a-0741-5428-bd14-a2903295bf8f
-- title:
--   Variable-length CBC-MAC is not a PRF (length extension)
-- statement:
--   For $\ell \ge 2$ there is a single distinguisher $D$, making at most two queries, both nonempty and distinct, such that for every keyed family $F : K \to G \to G$ with $K$ nonempty, $D$ distinguishes CBC-MAC of $F_k$ from a uniform random function on messages with advantage at least $1 - 1/|G|$. ($D$ queries $[0]$, receives $t$, queries $[0, -t]$ and accepts iff the answer is $t$.)
-- source:
--   Bellare–Kilian–Rogaway 2000, https://doi.org/10.1006/jcss.1999.1694 (variable-length insecurity)

import Mathlib
import Definitions.hex_9a.hex_8b.Def_CityCBC

open CityCBC

/-- **Variable-length CBC-MAC is not a PRF (length extension).** For `ℓ ≥ 2` there is a
single distinguisher `D`, making two distinct nonempty queries, that tells CBC-MAC from a
uniform random function on messages with advantage at least `1 - 1/|G|`, for every block
function: every keyed family `F` with a nonempty key space. (Query `[x]`, receive `t`,
query `[x, x - t]`, and output `1` iff the answer is `t` again.) -/
theorem CityCBC.length_extension {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    ∃ D : Dist (Msg G ℓ) G, D.QueryBounded 2 ∧ NonemptyQueries D ∧ NoRepeat D ∧
      ∀ (K : Type) [Fintype K] [Nonempty K] (F : K → G → G),
        1 - 1 / (Fintype.card G : ℝ)
          ≤ adv D (fun k => cbcMac (F k)) (fun R : Msg G ℓ → G => R) := by
  sorry
