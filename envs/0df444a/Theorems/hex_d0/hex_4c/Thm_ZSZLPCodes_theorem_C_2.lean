-- Prove2me | Theorems.hex_d0.hex_4c.Thm_ZSZLPCodes_theorem_C_2
-- name    : ZSZLPCodes.theorem_C_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:45.950687+00:00
-- url     : https://prove2.me/theorems/d04cd685-ed5f-5446-bca4-fd4f8abac1f4
-- title:
--   Theorem C.2 — commutator-subgroup distance bound $d\le(\mathrm{wt}(a)+\mathrm{wt}(b))\,|[G,G]|$
-- statement:
--   Let $G$ be a finite group, $R=\mathbb F_2[G]$, and $a,b\in R$ nonzero. The classical left 2BGA code with parity-check matrix $H_{\mathrm{left}}=(L[a]\ L[b])$ has minimum distance
--   $$d\le(\mathrm{wt}(a)+\mathrm{wt}(b))\,|[G,G]|,$$
--   where $[G,G]$ is the commutator subgroup.
--
--   Differences from the source:
--   - encoding: d; |[G, G]| → codeDistance in ℕ∞; Nat.card (commutator G); reason: Lean convention; same instances
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Theorem C.2, p. 51

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_58.hex_73.Def_ZSZLPCodes_TwoBlock

open Matrix

namespace ZSZLPCodes

/-- Theorem C.2 (arXiv:2607.27644v1, p. 51): for a finite group `G` and nonzero `a, b ∈ F₂[G]`,
the left 2BGA code `H_left = (L[a] L[b])` has `d ≤ (wt(a) + wt(b)) |[G, G]|`. -/
theorem theorem_C_2 {G : Type*} [Group G] [Fintype G] (a b : GA G)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    codeDistance (Hleft a b) ≤ (((wt a + wt b) * Nat.card (commutator G) : ℕ) : ℕ∞) := by sorry

end ZSZLPCodes
