-- Prove2me | Theorems.hex_72.hex_9a.Thm_CityIndiff_md_not_indiff
-- name    : CityIndiff.md_not_indiff
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:51.167735+00:00
-- url     : https://prove2.me/theorems/729a721f-ad5b-5eec-9afb-5ac59a35e12b
-- title:
--   Plain Merkle–Damgård is not indifferentiable
-- statement:
--   Let $S,B$ be finite with $B$ nonempty, $\ell\ge2$, $iv\in S$, and let $H^f$ be unpadded Merkle–Damgård with compression function $f:S\times B\to S$ on messages of $1,\dots,\ell$ blocks. For every simulator making at most $q_S$ random-oracle queries per invocation there is a distinguisher making at most $3$ queries with
--   $$\mathrm{Adv}^{\mathrm{indiff}}\ge 1-\frac{q_S}{|B|}-\frac1{|S|}.$$
-- source:
--   J.-S. Coron, Y. Dodis, C. Malinaud, P. Puniya, Merkle-Damgård revisited: how to construct a hash function, CRYPTO 2005, https://cs.nyu.edu/~dodis/ps/merkle.pdf (§3.2, length-extension distinguisher)

import Mathlib
import Definitions.hex_36.hex_bf.Def_CityIndiff

open CityIndiff

/-- **Plain Merkle–Damgård is not indifferentiable** (length extension, CDMP05 §3).
For a nonempty block set and unpadded MD on nonempty messages of at most `ℓ ≥ 2` blocks and EVERY simulator
`Sm` making at most `qS` random-oracle queries per invocation, there is a 3-query
distinguisher with advantage at least `1 - qS/|B| - 1/|S|`. -/
theorem CityIndiff.md_not_indiff {S B : Type} [Fintype S] [DecidableEq S] [Fintype B]
    [DecidableEq B] [Nonempty B] (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (iv : S) (qS : ℕ)
    (Sm : Sim (S × B) S (Msg B ℓ) S) (hS : ∀ ω st q, (Sm.step ω st q).depthLE qS) :
    ∃ D : Dist (S × B) S (Msg B ℓ) S, D.depthLE 3 ∧
      1 - (qS : ℝ) / Fintype.card B - 1 / Fintype.card S ≤
        advIndiff (mdC iv (Msg.toList (B := B) (ℓ := ℓ))) Sm D := by sorry
