-- Prove2me | Theorems.hex_93.hex_73.Thm_Cholak2026_cholak_theorem3
-- name    : Cholak2026.cholak_theorem3
-- status  : Open
-- author  : @LG
-- created : 2026-12-05T11:45:35.392757+00:00
-- url     : https://prove2.me/theorems/9373a595-828c-5721-aef7-bdbc6425ec3e
-- title:
--   GOAL (known): Theorem 3 — in 𝒩, BΣ⁰₂, finite-union-of-finite-c.e.-sets, and the Infinite Pigeonhole Principle are equivalent
-- statement:
--   # GOAL — Theorem 3: the three faces of $B\Sigma^0_2$
--
--   Verbatim (§2):
--
--   > "In $\mathcal N$, the following are equivalent:
--   > (a) Every finite union of finite c.e. sets is finite.
--   > (b) $B\Sigma^0_2$.
--   > (c) The Infinite Pigeonhole Principle."
--
--   Verbatim (§1.2, the bounding scheme):
--
--   > "$\forall i < n \exists b_i [\exists a \forall c\, \theta(i, b_i, a, c)] \implies
--   > \exists b \forall i < n \exists b_i < b [\exists a \forall c\, \theta(i, b_i, a, c)]$" (Equation (1))
--
--   **Formal statement.**
--   `Cholak2026.cholak_theorem3 {M} [Arith M] : (FiniteUnionFinite M ↔ BSig02 M) ∧ (FiniteUnionFinite M ↔ InfinitePHP M)` —
--   the conjunction of the two non-trivial biconditionals of Theorem 3.
--
--   **Modeling.** $B\Sigma^0_2$ is `BSig02`: Equation (1) restricted to
--   $\Sigma^0_2$-matrices $\exists a\, \forall c\, \theta$ with $\theta \in \Delta^0_0$
--   (`Arith.D0 θ`). "Every finite union of finite c.e. sets is finite" is
--   `FiniteUnionFinite` over the c.e. families `CeFamily` (membership
--   `W i x ↔ ∃ s, phi i x s`, `phi ∈ Δ^0_0`). The Infinite Pigeonhole Principle is
--   `InfinitePHP` with the instance/solution predicates of §1.3.
--
--   **Proof status (known).** Hirst [15] proved the corresponding reverse-mathematics
--   results (Theorem 1 of the paper); Cholak recasts them inside $\mathcal N$: (b) ⟹ (a)
--   via Equation (3) ("$\forall i<n \exists b_i [\forall t > b_i (W_{f(i), b_i} = W_{f(i), t})]
--   \implies \exists b \forall i < n [\forall t > b (W_{f(i), b} = W_{f(i), t})]$"), (a) ⟹ (b)
--   via the $\Sigma^0_1$-completeness of `FIN` (Equations (2), (4)), and (a) ↔ (c) via
--   the induced $\Sigma^0_1$ partial colorings. Not proved in Lean — stub (`sorry`).
-- source:
--   Cholak 2026, §2, Theorem 3 (recasting Hirst [15], Theorem 1): "In 𝒩, the following are equivalent: (a) Every finite union of finite c.e. sets is finite. (b) BΣ⁰₂. (c) The Infinite Pigeonhole Principle."

import Definitions.hex_8c.hex_34.Def_cholak_core

/-!
# GOAL — Theorem 3 of Cholak 2026: the three faces of BΣ⁰₂
-/

namespace Cholak2026

universe u

/-- **Theorem 3** (§2 — the paper's recasting of Hirst's Theorem 1(a)). In `𝒩`, the
following are equivalent:

* (a) every finite union of finite c.e. sets is finite
  (`Cholak2026.FiniteUnionFinite`);
* (b) the bounding scheme `BΣ⁰₂` (`Cholak2026.BSig02`);
* (c) the Infinite Pigeonhole Principle (`Cholak2026.InfinitePHP`).

The paper proves (b) ⇒ (a) via Equation (3), (a) ⇒ (b) via the Σ⁰₁-completeness of
`FIN` (Equations (2), (4)), and (a) ↔ (c) via the induced Σ⁰₁ partial colorings. -/
theorem cholak_theorem3 {M : Type u} [Arith M] :
    (FiniteUnionFinite M ↔ BSig02 M) ∧ (FiniteUnionFinite M ↔ InfinitePHP M) := by
  sorry

end Cholak2026
