-- Prove2me | Theorems.hex_5e.hex_34.Thm_TransvCZAlmostGood_invariant_form_I_xi
-- name    : TransvCZAlmostGood.invariant_form_I_xi
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:27.499628+00:00
-- url     : https://prove2.me/theorems/5e347c93-4165-51fc-ba1d-def174e13624
-- title:
--   Section 3.3, eq. (3.62) — $I_\xi$ is a cohomological invariant form and a sparse tensor
-- statement:
--   Let $X$ be a finite regular cell complex, $A_\#$ an approximate inverse, $\mathcal F$ a sheaf on $X$ over $\mathbb F_q$ ($q$ a power of $2$), and $\xi\in C_{i+j+k}(X,\mathcal F\otimes\mathcal F\otimes\mathcal F)$ a cycle. Define
--   $$I_\xi(\alpha,\beta,\theta)=\langle\alpha\smile\beta\smile\theta,\xi\rangle,\qquad\alpha\in C^i(X,\mathcal F),\ \beta\in C^j(X,\mathcal F),\ \theta\in C^k(X,\mathcal F).$$
--   1. **Invariance.** For cocycles $\alpha,\beta,\theta$ and coboundaries $y_1,y_2,y_3$ of degrees $i,j,k$: $I_\xi(\alpha+y_1,\beta+y_2,\theta+y_3)=I_\xi(\alpha,\beta,\theta)$; hence $I_\xi$ is a cohomological invariant form (Definition 2.14).
--   2. **Sparsity.** For a sparse family $\{X_n\}$ of regular cell complexes there is a constant $w'$ such that for every choice of approximate inverses, sheaves and cycles, every $I_\xi$ on every $X_n$ is a sparse tensor with constant $w'$.
--
--   The invariant forms $I_\xi$ induce the logical $C^{r-1}Z$ circuits of Section 5.
--
--   Differences from the source:
--   - generalization: finite regular cell complex (Definition 2.1) → regular cell poset `IsRegularCellPoset`: graded, even diamonds, two vertices per edge, closed cells F2-acyclic; reason: these are the properties of a regular CW face poset the paper uses (pp. 4, 12–14); every face poset of a finite regular cell complex satisfies them, so the Lean statement specializes to the source
--   - encoding: α ⌣ β ⌣ θ with F ⊗ F ⊗ F → (α ⌣ β) ⌣ θ with the sheaf (F ⊗ F) ⊗ F; reason: the chain-level product is not associative; the paper does not fix a bracketing and left association is the natural reading
--   - reading: "when X is sparse, I_ξ is a sparse tensor" → a sparse family with constant w gives a constant w′ (for the fixed degrees i, j, k) bounding every I_ξ at the level of cells, uniformly in the approximate inverse, sheaf and cycle; reason: sparsity is a property of families (Definition 2.5); the sparse-tensor notion is made precise as `TriFormSparse`
--   - encoding: C^p(X,F), C_p(X,F) as separate spaces → one space of all-degree (co)chains with the predicates IsDeg / IsChainDeg; products are indexed by the degrees; reason: same objects; a product is zero off its target degree
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Section 3.3, eqs. (3.61)–(3.62), pp. 16–17

import Mathlib
import Definitions.hex_1e.hex_23.Def_TransvCZAlmostGood_Subdivision
import Definitions.hex_1f.hex_b6.Def_TransvCZAlmostGood_Sparse

namespace TransvCZAlmostGood

/-- Section 3.3, eqs. (3.61)–(3.62): for a cycle `ξ ∈ C_{i+j+k}(X, F ⊗ F ⊗ F)`,
`I_ξ(α, β, θ) = ⟨α ⌣ β ⌣ θ, ξ⟩` is a cohomological invariant form (invariant under adding
coboundaries to cocycles), and for a sparse family of cell complexes `I_ξ` is a sparse tensor. -/
theorem invariant_form_I_xi {K : Type} [Field K] [Fintype K] [CharP K 2] (i j k : ℕ) :
    (∀ (X : Type) [PartialOrder X] [Fintype X] [CellPoset X], IsRegularCellPoset X →
      ∀ (A : (SD X → K) →ₗ[K] (X → K)), IsApproxInverse A →
      ∀ (F : PSheaf K X) (ξ : Chain ((F.tensor F).tensor F)), IsCycle (i + j + k) ξ →
      ∀ (α y₁ : Cochain F) (β y₂ : Cochain F) (θ y₃ : Cochain F),
        IsCocycle i α → IsCocycle j β → IsCocycle k θ →
        IsCoboundary i y₁ → IsCoboundary j y₂ → IsCoboundary k y₃ →
        pairing ((F.tensor F).tensor F)
            (cellCup A (i + j) k (F.tensor F) F (cellCup A i j F F (α + y₁) (β + y₂)) (θ + y₃)) ξ =
          pairing ((F.tensor F).tensor F)
            (cellCup A (i + j) k (F.tensor F) F (cellCup A i j F F α β) θ) ξ) ∧
    ∀ (X : ℕ → Type) [∀ n, PartialOrder (X n)] [∀ n, Fintype (X n)] [∀ n, CellPoset (X n)],
      (∀ n, IsRegularCellPoset (X n)) → ∀ w : ℕ, SparseFamily X w →
      ∃ w' : ℕ, ∀ (A : (n : ℕ) → (SD (X n) → K) →ₗ[K] (X n → K)), (∀ n, IsApproxInverse (A n)) →
        ∀ (F : (n : ℕ) → PSheaf K (X n)) (ξ : (n : ℕ) → Chain (((F n).tensor (F n)).tensor (F n)))
          (n : ℕ),
          TriFormSparse (fun (α β θ : Cochain (F n)) => pairing (((F n).tensor (F n)).tensor (F n))
            (cellCup (A n) (i + j) k ((F n).tensor (F n)) (F n)
              (cellCup (A n) i j (F n) (F n) α β) θ) (ξ n)) w' := by sorry

end TransvCZAlmostGood
