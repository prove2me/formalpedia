-- Prove2me | Theorems.hex_a5.hex_39.Thm_ZSZLPCodes_proposition_C_1
-- name    : ZSZLPCodes.proposition_C_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:45.273115+00:00
-- url     : https://prove2.me/theorems/a5399be5-1cec-5289-a220-97a3c6f1cf1a
-- title:
--   Proposition C.1 — abelian lifts give $d(C)\le\mathrm{wt}(a)+\mathrm{wt}(b)$
-- statement:
--   Let $G$ be a finite abelian group and $a,b\in\mathbb F_2[G]$ nonzero. The binary code $C$ with parity-check matrix $H=(A\ B)$ of (58), $A,B$ the regular representations of $a,b$, satisfies
--   $$d(C)\le\mathrm{wt}(a)+\mathrm{wt}(b).$$
--
--   Differences from the source:
--   - encoding: H = (A B) with A, B the regular representations of a, b for abelian G → Hleft a b = (L[a] L[b]); reason: for abelian G the left and right regular representations coincide
--   - encoding: d(C) → codeDistance in ℕ∞ (⊤ if ker H = 0); reason: Lean convention; no junk value 0
--   - generalization: (58) describes a, b with wt(a) = wt(b) = 3 (trinomials) → any nonzero a, b ∈ F₂[G]; reason: the proposition itself assumes only nonzero a, b and its Koszul-syzygy proof uses no weight condition; trinomials are a special case
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Proposition C.1, p. 50

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_58.hex_73.Def_ZSZLPCodes_TwoBlock

open Matrix

namespace ZSZLPCodes

/-- Proposition C.1 (arXiv:2607.27644v1, p. 50): for a finite abelian group `G` and nonzero
`a, b ∈ F₂[G]`, the code with parity-check matrix `H = (A B)` of (58) (`A, B` the regular
representations of `a, b`) has `d(C) ≤ wt(a) + wt(b)`. -/
theorem proposition_C_1 {G : Type*} [CommGroup G] [Fintype G] (a b : GA G)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    codeDistance (Hleft a b) ≤ ((wt a + wt b : ℕ) : ℕ∞) := by sorry

end ZSZLPCodes
