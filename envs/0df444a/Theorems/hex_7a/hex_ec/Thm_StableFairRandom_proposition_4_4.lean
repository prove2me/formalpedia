-- Prove2me | Theorems.hex_7a.hex_ec.Thm_StableFairRandom_proposition_4_4
-- name    : StableFairRandom.proposition_4_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:58:57.310012+00:00
-- url     : https://prove2.me/theorems/7aec66db-3ecb-5b0f-9cff-f6f56c4670ee
-- title:
--   Proposition 4.4 — every consistent weight vector yields the order-defined choice correspondence
-- statement:
--   Let agent $k$ have a matroid $F_k\subseteq 2^{A_k}$ and a matroid-responsive valuation with nonnegative weights $w_k$, and let $\succsim_k$ be the weak order over $A_k\cup\{\varnothing\}$ induced by $w_k$ (with $w_\varnothing=0$). For every weight vector $w$ consistent with $\succsim_k$ and every $X\subseteq A_k$, $C^w_k(X)=C_k(X)$.
--
--   Differences from the source:
--   - encoding: partner set $A_k$, outside option $\varnothing$ → a finite type `E` for $A_k$, `Option E` for $A_k\cup\{\varnothing\}$; reason: Lean convention; same instances
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Proposition 4.4, p. 19

import Mathlib
import Definitions.hex_d0.hex_00.Def_StableFairRandom_MatroidModel

namespace StableFairRandom

/-- **Proposition 4.4** (Imamura and Kawase, arXiv:2606.18574v2, Proposition 4.4, p. 19). Let
agent `k` have a matroid `F_k ⊆ 2^{A_k}` and a matroid-responsive valuation with nonnegative
weights `w_k`, and let `≿_k` be the weak order over `A_k ∪ {∅}` induced by `w_k` (with
`w_∅ = 0`). For every weight vector `w` consistent with `≿_k` and every `X ⊆ A_k`,
`C^w_k(X) = C_k(X)`.

**Formalization Note.** The ground set `E` is `A_k`; `A_k ∪ {∅}` is `Option E`; `C^w_k` is
`weightChoice F w` (argmax of `Σ_{a ∈ Y} w_a` over `Y ⊆ X`, `Y ∈ F_k`) and `C_k` is
`orderChoice F ≿_k` (no improving addition or exchange). -/
theorem proposition_4_4 {E : Type*} [Fintype E] [DecidableEq E] (F : Set (Finset E))
    (hF : IsMatroidFamily F) (wk : E → ℝ) (hwk : ∀ a, 0 ≤ wk a) (w : Option E → ℝ)
    (hw : IsConsistentWeight (reportOf wk) Set.univ w) (X : Finset E) :
    weightChoice F w X = orderChoice F (reportOf wk) X := by sorry

end StableFairRandom
