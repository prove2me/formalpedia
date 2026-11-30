-- Prove2me | Theorems.hex_96.hex_73.Thm_RamanujanNested_primeRadical_converges
-- name    : RamanujanNested.primeRadical_converges
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:58:46.567216+00:00
-- url     : https://prove2.me/theorems/96733500-8fd8-4a48-b782-ab732bed90db
-- title:
--   Ramanujan Nested: prime Radical converges
-- statement:
--   **Existence of a limit** for the prime-coefficient nested radical
--   (`a_k = p_k`, the paper's Appendix A.2 example) — the one case the paper
--   itself leaves as an open problem in v2 (see `RamanujanNested.lean`). Unlike
--   `HerschfeldClosure.lean`'s exact-value result for `a_k = N+k-2`, this only
--   establishes EXISTENCE of a finite limit, via a much cruder growth bound
--   (`p_k ≤ 4^k`, itself following from Bertrand's postulate). The exact value is
--   not pinned down here and is left open, matching the paper.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/PrimeChain.lean#L214-L225
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/PrimeChain.lean#L214-L225

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.PrimeCounting
public import Definitions.hex_c4.hex_e1.Def_RamanujanNested_PrimeChain
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology

theorem RamanujanNested.primeRadical_converges :
    ∃ L : ℝ, Tendsto (truncRadical primeCoeff) atTop (𝓝 L) ∧ L ≤ 17 := by sorry
