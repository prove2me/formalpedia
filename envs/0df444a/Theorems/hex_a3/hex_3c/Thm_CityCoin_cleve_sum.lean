-- Prove2me | Theorems.hex_a3.hex_3c.Thm_CityCoin_cleve_sum
-- name    : CityCoin.cleve_sum
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T02:14:17.241038+00:00
-- url     : https://prove2.me/theorems/a33ca326-0e28-5e40-9c77-879ac8c04527
-- title:
--   Cleve's fail-stop attacks: biases sum to at least 1/2
-- statement:
--   For every $r\ge1$ and every $r$-message protocol whose honest parties always agree, the biases of the $4r-1$ explicit fail-stop attacks ($A$ aborting at once; `attV i β` for $i<r$; `attW i β` for $i<r-1$) sum to at least $\tfrac12$.
-- source:
--   Cleve, Limits on the Security of Coin Flips when Half the Processors Are Faulty, STOC 1986, https://doi.org/10.1145/12130.12168

import Mathlib
import Definitions.hex_0f.hex_cd.Def_CityCoin

namespace CityCoin

/-- **Cleve's attacks (core).** For every `r`-message coin-flipping protocol (`r ≥ 1`) whose
honest parties always agree, the biases of the `4r - 1` explicit fail-stop attacks
(`A` aborting at once, `attV i β` for `i < r`, `attW i β` for `i < r - 1`) sum to at
least `1/2`. -/
theorem cleve_sum (P : Protocol) (r : ℕ) (hr : 0 < r) (hP : P.Agree r) :
    1 / 2 ≤ P.biasA r P.attStart +
      (∑ i ∈ Finset.range r, (P.biasV r i false + P.biasV r i true)) +
      ∑ i ∈ Finset.range (r - 1), (P.biasW r i false + P.biasW r i true) := by sorry

end CityCoin
