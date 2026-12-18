-- Prove2me | Theorems.hex_cd.hex_cd.Thm_LearnFairAlloc_theorem_3
-- name    : LearnFairAlloc.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:34.936229+00:00
-- url     : https://prove2.me/theorems/cdcdbc35-904c-5737-b246-355be00e28ce
-- title:
--   Theorem 3 — an almost-contiguous EF1 allocation exists for monotone goods
-- statement:
--   Let $n\ge 1$ agents have monotone goods valuations $v_1,\dots,v_n$ on the items $0,\dots,m-1$, ordered naturally. The valuations are arbitrary real set functions with $v_i(\emptyset)=0$, $v_i\ge 0$ and $S\subseteq T\Rightarrow v_i(S)\le v_i(T)$. Then there is an allocation of all items that is almost-contiguous, so each bundle is an interval plus at most one item, and that is EF1 in the sense of Definition 1.
--
--   Differences from the source:
--   - encoding: an arbitrary finite item set with any fixed ordering → the items `Fin m` in their natural order, with valuations arbitrary set functions on `Finset (Fin m)`; reason: relabel the items along the ordering; every instance and ordering is of this form.
--   - encoding: agents $N=[n]$ → `Fin n` with $0<n$; reason: the paper's agent set is nonempty, and with no agents no allocation of a nonempty item set exists.
-- source:
--   Liu, Kempe and Micha, arXiv:2606.31457v3, Theorem 3, p. 16 (PDF 17)

import Mathlib
import Definitions.hex_67.hex_53.Def_LearnFairAlloc_Model

namespace LearnFairAlloc

/-- Theorem 3 (arXiv:2606.31457v3, p. 16, PDF 17): for every goods instance with monotone
valuations on `n ≥ 1` agents and the items `Fin m` in their natural order, some allocation whose
bundles are each an interval plus at most one item is EF1 (Definition 1). -/
theorem theorem_3 (n m : ℕ) (hn : 0 < n) (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, IsMonotoneGoodsValuation (v i)) :
    ∃ A : Fin n → Finset (Fin m), IsAllocation A ∧ IsAlmostContiguous A ∧ IsEF1 v A := by sorry

end LearnFairAlloc
