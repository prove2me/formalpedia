-- Prove2me | Theorems.hex_89.hex_5b.Thm_CityICM_md_extract
-- name    : CityICM.md_extract
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:11.776494+00:00
-- url     : https://prove2.me/theorems/895bf91f-5885-56b3-a2e5-9d96ebbdf1b9
-- title:
--   Collision extraction for plain Merkle–Damgård without strengthening
-- statement:
--   Let $f:S\times M\to S$, $iv\in S$, and let $H_f(iv,\cdot)$ be plain Merkle–Damgård iteration (no padding, no length strengthening; the hash of the empty list is $iv$). If $bs\ne bs'$ and $H_f(iv,bs)=H_f(iv,bs')$, the explicit extractor `mdExtract` (a backward scan of the two lists of compression calls) returns a pair $(p,p')$ of compression inputs, both among the inputs evaluated when hashing $bs$ and $bs'$, with $p\ne p'\wedge f(p)=f(p')$, or with $f(p)=iv$.
-- source:
--   J. Black, P. Rogaway, T. Shrimpton, Black-Box Analysis of the Block-Cipher-Based Hash-Function Constructions from PGV, CRYPTO 2002, https://eprint.iacr.org/2002/066 (the combinatorial core of the Merkle–Damgård lemma for the ideal-cipher model; cited by content, internal numbering not checked)

import Mathlib
import Definitions.hex_45.hex_0b.Def_CityICM

namespace CityICM

/-- **Merkle–Damgård collision extraction without strengthening.** For every compression
function `f`, initial value `iv` and block lists `bs ≠ bs'` with the same plain
Merkle–Damgård hash, the extractor `mdExtract` returns two compression inputs, both among
the inputs evaluated when hashing `bs` and `bs'`, that are a collision of `f` or contain
a preimage of `iv` under `f`. -/
theorem md_extract {S M : Type} [DecidableEq S] [DecidableEq M] (f : S × M → S) (iv : S)
    (bs bs' : List M) (hne : bs ≠ bs') (heq : mdHash f iv bs = mdHash f iv bs') :
    ∃ p p', mdExtract f iv bs bs' = some (p, p') ∧
      p ∈ mdInputs f iv bs ++ mdInputs f iv bs' ∧
      p' ∈ mdInputs f iv bs ++ mdInputs f iv bs' ∧
      CompWin f iv p p' := by
  sorry

end CityICM
