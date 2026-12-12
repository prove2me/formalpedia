-- Prove2me | Theorems.hex_ab.hex_97.Thm_NumberField_exists_finset_submodule_forall_approxDomain_subset
-- name    : NumberField.exists_finset_submodule_forall_approxDomain_subset
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-12T07:09:14.71053+00:00
-- url     : https://prove2.me/theorems/ab9743d9-1202-5a7d-aaed-a3d601f6cab0
-- title:
--   The parametric Subspace Theorem
-- statement:
--   Let $K$ be a number field and $N\ge2$. At every infinite place and each finite place in a fixed finite set $S$, fix $N$ independent $K$-linear forms $L_{v,i}$ on $K^N$ and real exponents $c_{v,i}$. Assume the sum of these exponents is negative when counted with multiplicity at infinite places and once at finite places. Then there are a finite family of proper $K$-linear subspaces of $K^N$ and a real threshold $Q_0$ such that, for every real $Q\ge Q_0$, one member contains the whole approximation domain at level $Q$. This domain consists of vectors integral outside $S$ satisfying $|L_{v,i}(x)|_v\le Q^{c_{v,i}}$ at the specified places. The family and threshold are fixed before $Q$, while the member may depend on $Q$.
-- source:
--   Ralf Stephan, Subspace Theorems, NumberField.exists_finset_submodule_forall_approxDomain_subset, https://github.com/rwst/Subspace-Theorems/blob/c98e05fbc89b07c4fca5f45e9a1d0bf7ac97c0ba/DiophantineApproximation/ParametricSubspace.lean (Apache 2.0). Adapted to Lean 4.33.1 with the imported height definitions. Part of the proof of the integer-vector subspace theorem https://prove2.me/theorems/fce873f8-d594-4fb4-8f8a-e6c58c6ee72d.

import Definitions.hex_0e.hex_46.Def_Stephan_subspace_height_data

set_option autoImplicit false

section

open Filter Finset Module NumberField NumberField.mixedEmbedding exteriorPower

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
  {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}

open scoped Classical

theorem exists_finset_submodule_forall_approxDomain_subset [Nontrivial ι]
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ}
    (hc : approxWeight Sfin c < 0) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∃ Q₀ : ℝ, ∀ Q ≥ Q₀, ∃ W ∈ T, approxDomain Sfin L c Q ⊆ W := by sorry

end NumberField

end
