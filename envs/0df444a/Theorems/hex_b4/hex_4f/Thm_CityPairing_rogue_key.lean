-- Prove2me | Theorems.hex_b4.hex_4f.Thm_CityPairing_rogue_key
-- name    : CityPairing.rogue_key
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:23.559184+00:00
-- url     : https://prove2.me/theorems/b44ff3d5-edff-5840-bde2-7a920e27b66f
-- title:
--   Rogue-key attack on aggregation of equal messages
-- statement:
--   If aggregate verification does not require distinct messages and at least one further signer is allowed ($n\ge1$), the forger $\mathrm{rogueForger}(m)$, which registers the second key $P-pk$ on the same message $m$ and outputs the aggregate $H(m)$ without any signing query, wins the aggregate chosen-key game with probability $1$.
-- source:
--   D. Boneh, C. Gentry, B. Lynn, H. Shacham, Aggregate and Verifiably Encrypted Signatures from Bilinear Maps, EUROCRYPT 2003, https://eprint.iacr.org/2002/175

import Mathlib
import Definitions.hex_e3.hex_e9.Def_CityPairing

namespace CityPairing

/-- **Rogue-key attack (BGLS03 §3).** If aggregate verification does not require distinct
messages (`distinct = false`), the forger `rogueForger B m`, which registers the second key
`P - pk` on the same message and makes no signing query, wins the aggregate chosen-key game
with probability `1` as soon as one further signer is allowed. -/
theorem rogue_key {p : ℕ} [Fact p.Prime] {G GT : Type} [AddCommGroup G] [Module (ZMod p) G]
    [Fintype G] [DecidableEq G] [AddCommGroup GT] [Module (ZMod p) GT]
    {M : Type} [Fintype M] [DecidableEq M] (B : BilinGroup p G GT) (n qS : ℕ) (hn : 1 ≤ n)
    (m : M) :
    advAgg B false n qS (rogueForger B m) = 1 := by sorry

end CityPairing
