-- Prove2me | Theorems.hex_6c.hex_bc.Thm_HarrowThesis_Resources_lemma_1_4
-- name    : HarrowThesis.Resources.lemma_1_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:13:34.862804+00:00
-- url     : https://prove2.me/theorems/6cbce375-1d60-5380-90dd-104f13155166
-- title:
--   Lemma 1.4 (corrected: constant 4 in part 2) — monotonicity, continuity in the test state, subadditivity and the chain bound for ‖·‖_ω
-- statement:
--   For density operators $\omega^A,\omega'^{AA'},\sigma^A,\rho^{A'},\Omega$ and quantum operations $\mathcal M',\mathcal N':AA'B\to C$, $\mathcal M,\mathcal N:AB\to C$, $\mathcal K,\mathcal L:A'B'\to C'$ (all systems finite), with $\|\cdot\|_\omega$ the relative distance of Eq. (1.3):
--   1. if $\omega'\supseteq\omega$ then $\|\mathcal M'-\mathcal N'\|_{\omega'}\le\|\mathcal M'-\mathcal N'\|_{\omega}$ (relative input $AA'$ on the left, $A$ on the right);
--   2. $\|\mathcal M-\mathcal N\|_\omega\le\|\mathcal M-\mathcal N\|_\sigma+4\sqrt{\|\omega-\sigma\|_1}$;
--   3. $\|\mathcal M\otimes\mathcal K-\mathcal N\otimes\mathcal L\|_{\omega\otimes\rho}\le\|\mathcal M-\mathcal N\|_\omega+\|\mathcal K-\mathcal L\|_\rho$;
--   4. for quantum operations $\mathcal M_i,\mathcal N_i:X_{i-1}\to X_i$, $i=1,\dots,k$, and a state $\Omega$ on $X_0$: $\|\mathcal M_k\circ\dots\circ\mathcal M_1-\mathcal N_k\circ\dots\circ\mathcal N_1\|_\Omega\le\sum_i\|\mathcal M_i-\mathcal N_i\|_{(\mathcal M_{i-1}\circ\dots\circ\mathcal M_1)(\Omega)}$.
--
--   Differences from the source:
--   - correction: Lemma 1.4(2): ‖M − N‖_ω ≤ ‖M − N‖_σ + 2√‖ω − σ‖₁ → ‖M − N‖_ω ≤ ‖M − N‖_σ + 4√‖ω − σ‖₁; reason: false with 2: A a qubit, B trivial, M = id, N = conjugation by Z, ω = diag(1−p, p), σ = |0⟩⟨0|; the purification √(1−p)|00⟩ + √p|11⟩ gives ‖M − N‖_ω = 4√(p(1−p)), while ‖M − N‖_σ = 0 and 2√‖ω − σ‖₁ = 2√(2p) (p = 0.01: 0.398 > 0.283). The proof route (Lemma 1.3: an extension ζ′ ⊇ σ with ‖ζ − ζ′‖₁ ≤ 2√‖ω − σ‖₁, then ‖(M − N)(ζ − ζ′)‖₁ ≤ 2‖ζ − ζ′‖₁) gives 4
--   - reading: part 4 with M_i, N_i : A_iA*_i → A_{i+1}Â_{i+1}, Ω^{A_1}, distances relative to (M_{i−1}∘⋯∘M_1)(Ω) → a chain M_i, N_i : X_{i−1} → X_i (0-indexed) with Ω a state on the whole input X_0 of M_1; each term relative to the whole state (M_{i−1}∘⋯∘M_1)(Ω); reason: (M_{i−1}∘⋯∘M_1)(Ω) is a state only if Ω is the whole input of M_1; the starred and hatted systems are absorbed into X_i (the use in the proof of Lemma 1.9 is of this form)
--   - encoding: ‖M − N‖_ω := max over extensions ζ^{RA1A2} ⊇ ω → supremum in [0, ∞] over reference systems Fin k of every size k and extensions ζ; reason: the maximum is attained (w.l.o.g. at a purification, R of dimension dim A1A2) and finite, so sup and max agree; same instances
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Lemma 1.4, p. 27

import Mathlib
import Definitions.hex_4e.hex_db.Def_HarrowThesis_Resources_opDist

open scoped Matrix ComplexOrder MatrixMap Kronecker

namespace HarrowThesis.Resources

/-- **Lemma 1.4** (corrected: constant `4` in part 2), Harrow, *Applications of coherent classical communication and the Schur transform to quantum
information theory*, arXiv:quant-ph/0512255v1, p. 27. For density operators
`ω^A, ω′^{AA′}, σ^A, ρ^{A′}, Ω` and quantum operations
`M′, N′ : AA′B → C`, `M, N : AB → C`, `K, L : A′B′ → C′`, `M_i, N_i` (all systems finite):
1. if `ω′ ⊇ ω` then `‖M′ − N′‖_{ω′} ≤ ‖M′ − N′‖_ω` (relative input `AA′` on the left, `A` on the right);
2. `‖M − N‖_ω ≤ ‖M − N‖_σ + 4√‖ω − σ‖₁` (printed with `2`, which fails: see `DISPROOF.md`);
3. `‖M ⊗ K − N ⊗ L‖_{ω⊗ρ} ≤ ‖M − N‖_ω + ‖K − L‖_ρ`;
4. for a chain `M_i, N_i : X_{i-1} → X_i` (`i = 1, …, k`, here 0-indexed) and a state `Ω` on `X_0`,
   `‖M_k ∘ ⋯ ∘ M_1 − N_k ∘ ⋯ ∘ N_1‖_Ω ≤ Σ_i ‖M_i − N_i‖_{(M_{i−1} ∘ ⋯ ∘ M_1)(Ω)}`. -/
theorem lemma_1_4 :
    (∀ (A A' B C : Type) [Fintype A] [Fintype A'] [Fintype B] [Fintype C] [DecidableEq A]
      [DecidableEq A'] [DecidableEq B] [DecidableEq C]
      (M' N' : MatrixMap ((A × A') × B) C ℂ) (ω' : Matrix (A × A') (A × A') ℂ)
      (ω : Matrix A A ℂ), IsOperation M' → IsOperation N' → IsDensity ω' → IsDensity ω →
      ptraceSnd ω' = ω →
      opDist M' N' ω' ≤ opDist (reindexIn (Equiv.prodAssoc A A' B).symm M')
        (reindexIn (Equiv.prodAssoc A A' B).symm N') ω) ∧
    (∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B]
      [DecidableEq C] (M N : MatrixMap (A × B) C ℂ) (ω σ : Matrix A A ℂ),
      IsOperation M → IsOperation N → IsDensity ω → IsDensity σ →
      opDist M N ω ≤ opDist M N σ + ENNReal.ofReal (4 * Real.sqrt (traceNorm (ω - σ)))) ∧
    (∀ (A B C A' B' C' : Type) [Fintype A] [Fintype B] [Fintype C] [Fintype A'] [Fintype B']
      [Fintype C'] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq A']
      [DecidableEq B'] [DecidableEq C'] (M N : MatrixMap (A × B) C ℂ)
      (K L : MatrixMap (A' × B') C' ℂ) (ω : Matrix A A ℂ) (ρ : Matrix A' A' ℂ),
      IsOperation M → IsOperation N → IsOperation K → IsOperation L → IsDensity ω →
      IsDensity ρ →
      opDist (reindexIn (Equiv.prodProdProdComm A A' B B') (M ⊗ₖₘ K))
          (reindexIn (Equiv.prodProdProdComm A A' B B') (N ⊗ₖₘ L)) (ω ⊗ₖ ρ) ≤
        opDist M N ω + opDist K L ρ) ∧
    (∀ (X : ℕ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
      (M N : (i : ℕ) → MatrixMap (X i) (X (i + 1)) ℂ) (Ω : Matrix (X 0) (X 0) ℂ) (k : ℕ),
      (∀ i, IsOperation (M i)) → (∀ i, IsOperation (N i)) → IsDensity Ω →
      opDist (onRel (chainComp M k)) (onRel (chainComp N k)) Ω ≤
        ∑ i ∈ Finset.range k, opDist (onRel (M i)) (onRel (N i)) (chainComp M i Ω)) := by sorry

end HarrowThesis.Resources
