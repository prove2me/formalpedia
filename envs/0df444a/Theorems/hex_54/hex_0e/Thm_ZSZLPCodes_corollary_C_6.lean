-- Prove2me | Theorems.hex_54.hex_0e.Thm_ZSZLPCodes_corollary_C_6
-- name    : ZSZLPCodes.corollary_C_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:56.410346+00:00
-- url     : https://prove2.me/theorems/540e50c1-00ab-5ec6-ae36-d513e7b351b3
-- title:
--   Corollary C.6 — dihedral girth–distance dichotomy: $\mathrm{girth}(H_{\mathrm{left}})=4$ or $d\le\mathrm{wt}(a)+\mathrm{wt}(b)$
-- statement:
--   Let $\ell_1\ge1$ and let $G=\mathbb Z_{\ell_1}\rtimes_q\mathbb Z_2$ with $q=\ell_1-1$ be the dihedral group of order $2\ell_1$. For all $a,b\in\mathbb F_2[G]$ with at least two distinct monomial terms each,
--   $$\mathrm{girth}(H_{\mathrm{left}})=4\quad\text{or}\quad d\le\mathrm{wt}(a)+\mathrm{wt}(b),$$
--   where $H_{\mathrm{left}}=(L[a]\ L[b])$ and $d$ is its minimum distance. In particular no dihedral 2BGA code has both girth above $4$ and distance above the abelian bound.
--
--   Differences from the source:
--   - encoding: the dihedral group Z_{ℓ1} ⋊_{ℓ1−1} Z_2 of order 2ℓ1 → DihedralZSZ ℓ₁ = ZSZ ℓ₁ 2 (ℓ₁ − 1) with [NeZero ℓ₁]; reason: the paper's own description of the group
--   - encoding: at least two distinct monomial terms → 2 ≤ wt; reason: same condition
--   - reading: the 'In particular' sentence → covered by the same disjunction; reason: it restates (82)
--   - encoding: girth; d → egirth of the Tanner graph; codeDistance in ℕ∞; reason: Lean convention; same instances
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Corollary C.6, p. 54

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_58.hex_73.Def_ZSZLPCodes_TwoBlock
import Definitions.hex_a3.hex_ec.Def_ZSZLPCodes_TannerGraph
import Definitions.hex_fe.hex_80.Def_ZSZLPCodes_ZSZGroup

namespace ZSZLPCodes

/-- Corollary C.6 (arXiv:2607.27644v1, p. 54): for the dihedral group
`G = Z_{ℓ₁} ⋊_q Z_2`, `q = ℓ₁ − 1`, of order `2ℓ₁` and `a, b ∈ F₂[G]` with at least two distinct
monomial terms each, `girth(H_left) = 4` or `d ≤ wt(a) + wt(b)` for `H_left = (L[a] L[b])`. -/
theorem corollary_C_6 (ℓ₁ : ℕ) [NeZero ℓ₁] (a b : GA (DihedralZSZ ℓ₁))
    (ha : 2 ≤ wt a) (hb : 2 ≤ wt b) :
    girth (Hleft a b) = 4 ∨ codeDistance (Hleft a b) ≤ ((wt a + wt b : ℕ) : ℕ∞) := by sorry

end ZSZLPCodes
