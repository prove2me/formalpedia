-- Prove2me | Theorems.hex_77.hex_14.Thm_OptCompact_oblivious_sort
-- name    : OptCompact.oblivious_sort
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-09T21:59:14.409707+00:00
-- url     : https://prove2.me/theorems/77144574-fc4f-520e-b659-c9e44c842b3c
-- title:
--   Theorem 4.1: oblivious sorting of records in $O(sn\log n)$
-- statement:
--   Let $w,s,n\in\mathbb N$ with $s\ge1$, and let $\mathrm{key}$ map words to $\mathbb N$. There is a deterministic oblivious circuit $c$ whose gates touch at most $8$ cells each, with
--   $$\mathrm{cost}(c)\le 10^{65}\cdot s\cdot n\cdot\lceil\log_2 n\rceil,$$
--   and a map $\sigma$ from key vectors to permutations of $\{0,\dots,n-1\}$, such that for every array $x$ of $n$ records of $s$ words stored from address $0$, the first $n$ records of the final memory are
--   $$y=x\circ\sigma\bigl(\mathrm{key}(\mathrm{hdr}(x_0)),\dots,\mathrm{key}(\mathrm{hdr}(x_{n-1}))\bigr),$$
--   and the keys of $y$ are nondecreasing.
--
--   This is Theorem 4.1 of OptORAMa (oblivious sorting via the AKS network) for records of $s$ words, with an explicit constant. The routing depends only on the keys, never on the rest of the records.
--
--   **Formalization Note** $\lceil\log_2 n\rceil$ is `Nat.clog 2 n`, which is $0$ for $n\le1$. No relation between $n$ and $w$ is assumed.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892 (Nov 2020 version), https://eprint.iacr.org/2018/892, Theorem 4.1 (Ajtai–Komlós–Szemerédi)

import Mathlib
import Definitions.hex_50.hex_15.Def_OptCompact

namespace OptCompact

open OblivCircuit

/-- **Theorem 4.1 (oblivious sorting, from AKS), explicit.** For all word sizes `w`, record
sizes `s ≥ 1`, array lengths `n` and keys `key` (a function of the header word), there is a
deterministic oblivious circuit whose gates touch at most `8` cells each, of cost at most
`10^65 · s · n · ⌈log₂ n⌉`, that sorts every array of `n` records by key. The routing depends only on the key vector: the output is `x ∘ σ(keys of x)`. -/theorem oblivious_sort (w s n : ℕ) (hs : 0 < s) (key : Word w → ℕ) :
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧
      c.cost ≤ 10 ^ 65 * s * n * Nat.clog 2 n ∧
      ∃ σ : (Fin n → ℕ) → Equiv.Perm (Fin n),
      ∀ (x : Fin n → Rec w s) (t : c.Tape),
        readRecs w s n 0 (c.run t (loadRecs x)) = x ∘ σ (fun i => key (header hs (x i))) ∧
        IsSortedBy (fun r => key (header hs r)) x (readRecs w s n 0 (c.run t (loadRecs x))) := by
  sorry

end OptCompact
