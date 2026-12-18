-- Prove2me | Theorems.hex_99.hex_63.Thm_ChoiAlmostIID_lemma_1
-- name    : ChoiAlmostIID.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:19.143679+00:00
-- url     : https://prove2.me/theorems/99637fd0-2204-5f3a-902e-d7c036b800ee
-- title:
--   Lemma 1 (isomorphism between operator and vector defect subspaces), Eqs. (11)-(12)
-- statement:
--   Let $V\in\mathcal L(A,C)$ be an isometry and $n\ge1$, $0\le m\le n$ integers. Then
--   $$\{|K\rangle\rangle_{C^nA'^n}:K\in\mathcal K(A^n\to C^n,V^{\otimes m})\}=\mathcal V(\mathcal H_{CA'}^{\otimes n},|V\rangle\rangle_{CA'}^{\otimes m})\qquad(11)$$
--   and vectorization restricts to an isometric isomorphism $\operatorname{span}\mathcal K(A^n\to C^n,V^{\otimes m})\simeq\operatorname{span}\mathcal V(\mathcal H_{CA'}^{\otimes n},|V\rangle\rangle^{\otimes m})$ (12). Vectorization is normalized, $|X\rangle\rangle=(X\otimes1)|\Omega\rangle^{\otimes k}$ with $|\Omega\rangle=d_A^{-1/2}\sum_i|i\rangle|i\rangle$, and $\operatorname{span}\mathcal K$ carries $\langle X,Y\rangle_{\mathrm{nHS}}=d_A^{-n}\mathrm{Tr}(X^\dagger Y)$. In Lean (12) reads: vectorization maps $\operatorname{span}\mathcal K$ onto $\operatorname{span}\mathcal V$ and $\langle\langle X|Y\rangle\rangle=\langle X,Y\rangle_{\mathrm{nHS}}$ on $\operatorname{span}\mathcal K$.
--
--   Differences from the source:
--   - encoding: finite-dimensional (nonzero) Hilbert spaces A, B, E and their n-fold tensor products → C^a for a finite nonempty index type a; A^n indexed by Fin n -> a; composite sites (BE)^n by Fin n -> b x e; reason: Lean convention; nonzero dimension is presupposed by |Omega>, J(.) and <.,.>_nHS (Section 2), so only undefined cases are excluded
--   - encoding: B^nE^n (resp. C^nA prime^n) with the site-wise grouping fixed by the paper → the composite-site system Fin n -> b x e (resp. Fin n -> c x a); Tr_{E^n} sums the e-coordinates; reason: the paper itself identifies (BE)^n with B^nE^n site by site (pp. 6, 9); same instances
--   - encoding: vectorization restricts to an isometric isomorphism span K ~ span V → the image of span K under vectorization is span V, and the inner product is preserved on span K; reason: an inner-product-preserving linear map is injective, so the two clauses say exactly that the restriction is an isometric isomorphism onto span V
-- source:
--   arXiv:2610.00442v1, Lemma 1, p. 7

import Mathlib
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

namespace ChoiAlmostIID

/-- Lemma 1, Eqs. (11)-(12), p. 7 (isomorphism between operator and vector defect subspaces):
for an isometry `V ∈ ℒ(A, C)` and integers `n ≥ 1`, `0 ≤ m ≤ n`,
(11) `{|K⟩⟩_{C^nA'^n} : K ∈ 𝒦(A^n → C^n, V^{⊗m})} = 𝒱(ℋ_{CA'}^{⊗n}, |V⟩⟩^{⊗m})` (with `C^nA'^n`
grouped site-wise as `(CA')^{⊗n}`), and (12) vectorization restricts to an isometric isomorphism
`span 𝒦 ≃ span 𝒱`: it maps `span 𝒦` onto `span 𝒱` and preserves the inner product
(`⟨⟨X|Y⟩⟩ = ⟨X, Y⟩_nHS`, which also gives injectivity). -/
theorem lemma_1 {a c : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype c] [DecidableEq c]
    [Nonempty c] (V : Matrix c a ℂ) (hV : IsIsometry V) (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ n) :
    vecSites '' opDefectSet n m V = defectSet n m (vec1 V) ∧
    vecSites '' (Submodule.span ℂ (opDefectSet n m V) : Set (Matrix (Fin n → c) (Fin n → a) ℂ)) =
      (Submodule.span ℂ (defectSet n m (vec1 V)) : Set ((Fin n → c × a) → ℂ)) ∧
    ∀ X ∈ Submodule.span ℂ (opDefectSet n m V), ∀ Y ∈ Submodule.span ℂ (opDefectSet n m V),
      star (vecSites X) ⬝ᵥ vecSites Y = nHS X Y := by sorry

end ChoiAlmostIID
