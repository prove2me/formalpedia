-- Prove2me | Theorems.hex_5f.hex_5b.Thm_MittenQLDPC_proposition_3
-- name    : MittenQLDPC.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:28.522928+00:00
-- url     : https://prove2.me/theorems/5f5ba948-59a5-5894-967f-8266228f7f73
-- title:
--   Proposition 3 — the commutator subgroup sum $\sigma$ is central and killed by $1+c$ and by $ab+ba$
-- statement:
--   Let $G$ be a finite group with commutator subgroup $K=[G,G]$ and $\sigma=\sum_{k\in K}k\in\mathbb F_2[G]$. Then (1) $g\sigma=\sigma g$ for all $g\in G$; (2) $(1+c)\sigma=0$ for every $c\in K$; (3) $(ab+ba)\sigma=0$ for all $a,b\in\mathbb F_2[G]$.
--
--   Differences from the source:
--   - encoding: commutator subgroup [G, G] → Mathlib's commutator G; reason: the same subgroup
-- source:
--   arXiv:2607.28795v2, Proposition 3, p. 64

import Mathlib
import Definitions.hex_10.hex_72.Def_MittenQLDPC_GroupBounds

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Proposition 3** (Properties of the commutator subgroup sum, arXiv:2607.28795v2, p. 64). Let `G`
be a finite group with commutator subgroup `K = [G, G]` and `σ = Σ_{k∈K} k ∈ F₂[G]`. Then
1. `σ` is central: `g σ = σ g` for all `g ∈ G`;
2. `(1 + c) σ = 0` for every `c ∈ K`;
3. `(a b + b a) σ = 0` for all `a, b ∈ F₂[G]`. -/
theorem proposition_3 (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (∀ g : G, gOf g * commSum G = commSum G * gOf g) ∧
    (∀ c ∈ commutator G, (1 + gOf c) * commSum G = 0) ∧
    ∀ a b : GA G, (a * b + b * a) * commSum G = 0 := by sorry

end MittenQLDPC
