-- Prove2me | Theorems.hex_51.hex_0a.Thm_TomamichelThesis_MinMax_lemma_A_1
-- name    : TomamichelThesis.MinMax.lemma_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T14:32:47.748484+00:00
-- url     : https://prove2.me/theorems/510aabb0-f16c-575a-be8d-1f6ea0c4a23c
-- title:
--   Lemma A.1 — $\operatorname{tr}_{\mathcal H''}(\mathcal E[M])\le\|\mathcal E^\dagger[1]\|_\infty\operatorname{tr}_{\mathcal H'}(M)$ for a CPM on the other factor
-- statement:
--   Let $M\in\mathcal P(\mathcal H\otimes\mathcal H')$ and let $\mathcal E$ be a completely positive map from $\mathcal H'$ to $\mathcal H''$, applied to $M$ as $\mathrm{id}_{\mathcal H}\otimes\mathcal E$. Then
--   $$\operatorname{tr}_{\mathcal H''}\big(\mathcal E[M]\big)\le\big\|\mathcal E^\dagger[1]\big\|_\infty\operatorname{tr}_{\mathcal H'}(M)$$
--   as operators on $\mathcal H$, where $\mathcal E^\dagger[1]=\sum_kE_k^\dagger E_k$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces $\mathcal H_A,\mathcal H_B$ and operators on them → `Matrix a a ℂ` for finite index types, bipartite index `a × b` (Kronecker order), partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`, operator inequality $X\le Y$ as `(Y - X).PosSemidef`; reason: Lean convention; same instances
--   - encoding: completely positive map (Definition 2.2), trace non-increasing ($\operatorname{tr}\mathcal E[M]\le\operatorname{tr}M$ on $\mathcal P$), sub-unital ($\mathcal F[1]\le 1$) → a finite family of Kraus operators $E_k$ with $\mathcal E[X]=\sum_k E_kXE_k^\dagger$ (`krausMap`), acting on one tensor factor as $1\otimes E_k$ (`onRight`) or $F_k\otimes 1$ (`onLeft`); `IsTraceNonIncreasing`, `IsSubUnital` state the thesis's defining inequalities; reason: Lemma 2.3 (p. 33): a map is a CPM iff it has a finite Kraus representation; same instances
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Lemma A.1, p. 153

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_dd.hex_1e.Def_TomamichelThesis_MinMax_Operators
import Definitions.hex_eb.hex_e4.Def_TomamichelThesis_MinMax_Entropies

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.MinMax

/-- **Lemma A.1**, arXiv:1203.2142v2, p. 153. Let `M ∈ P(H ⊗ H')` and let `E` be a CPM from
`H'` to `H''` (acting as `id_H ⊗ E`). Then `tr_{H''}(E[M]) ≤ ‖E†[1]‖∞ tr_{H'}(M)`. -/
theorem lemma_A_1 {h h' h'' κ : Type} [Fintype h] [Fintype h'] [Fintype h''] [Fintype κ]
    [DecidableEq h] [DecidableEq h'] [DecidableEq h'']
    (M : Matrix (h × h') (h × h') ℂ) (hM : M.PosSemidef) (E : κ → Matrix h'' h' ℂ) :
    (((opNorm (krausAdj E (1 : Matrix h'' h'' ℂ)) : ℝ) : ℂ) • WildeQIT.partialTraceRight M -
      WildeQIT.partialTraceRight (krausMap (onRight (m := h) E) M)).PosSemidef := by sorry

end TomamichelThesis.MinMax
