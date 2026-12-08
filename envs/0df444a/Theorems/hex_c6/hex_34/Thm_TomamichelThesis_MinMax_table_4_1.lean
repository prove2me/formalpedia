-- Prove2me | Theorems.hex_c6.hex_34.Thm_TomamichelThesis_MinMax_table_4_1
-- name    : TomamichelThesis.MinMax.table_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:32:46.727505+00:00
-- url     : https://prove2.me/theorems/c634f35f-b70f-5a85-9aaf-0dcb0bc85fa3
-- title:
--   Table 4.1 — the eight properties of the SDP functional $\Phi$ (corrected: equality in iii for $K,L\ge0$; viii for $L\ge0$ or $K\ge0$)
-- statement:
--   Let $K,L$ be Hermitian on $\mathcal H_{AB}$ and $M\in\mathcal P(\mathcal H_{AB})$, $\Phi=\Phi_{A|B}$.
--
--   1. **Multiplication with scalar.** For $\lambda\ge0$: $\Phi(\lambda K)=\lambda\Phi(K)$.
--   2. **Monotonicity.** $K\ge L\implies\Phi(K)\ge\Phi(L)$.
--   3. **Sub-additivity.** $\Phi(K+L)\le\Phi(K)+\Phi(L)$. Furthermore, for $K,L\ge0$, equality holds if $K_B=\operatorname{tr}_AK$ and $L_B=\operatorname{tr}_AL$ have orthogonal support ($K_BL_B=0$).
--   4. **Convexity.** $\Phi(\lambda K+(1-\lambda)L)\le\lambda\Phi(K)+(1-\lambda)\Phi(L)$ for $\lambda\in[0,1]$.
--   5. **Invariance under isometries.** For isometries $U:\mathcal H_A\to\mathcal H_{A'}$, $V:\mathcal H_B\to\mathcal H_{B'}$: $\Phi_{A'|B'}\big((U\otimes V)K(U^\dagger\otimes V^\dagger)\big)=\Phi(K)$.
--   6. **Data processing.** If $\mathcal E$ is a trace non-increasing CPM from $B$ to $B'$ and $\mathcal F$ a sub-unital CPM from $A$ to $A'$ ($\mathcal F[1_A]\le 1_{A'}$), then $\Phi_{A|B'}(\mathcal E[M])\le\Phi(M)$ and $\Phi_{A'|B}(\mathcal F[M])\le\Phi(M)$.
--   7. **Data processing on extension.** If $M\in\mathcal P(\mathcal H_{ABC})$ and $\mathcal E$ is a trace non-increasing CPM from $C$ to $C'$, then $\Phi_{A|B}\big(\operatorname{tr}_{C'}\mathcal E[M]\big)\le\Phi_{A|B}\big(\operatorname{tr}_CM\big)$.
--   8. **Tensor product.** For Hermitian $L$ on $\mathcal H_{A_1B_1}$ and $K$ on $\mathcal H_{A_2B_2}$: $\Phi_{A_1|B_1}(L)\,\Phi_{A_2|B_2}(K)\le\Phi_{A_1A_2|B_1B_2}(L\otimes K)$, with equality $\Phi_{A_1A_2|B_1B_2}(L\otimes K)=\Phi_{A_1|B_1}(L)\,\Phi_{A_2|B_2}(K)$ when $L\ge0$ or $K\ge0$.
--
--   Differences from the source:
--   - correction: iii: equality $\Phi(K+L)=\Phi(K)+\Phi(L)$ for Hermitian $K,L$ whose marginals $K_B,L_B$ have orthogonal support → equality for positive semi-definite $K,L$ with $K_BL_B=0$; reason: false for Hermitian arguments: with $d_A=2$, $d_B=1$ take $K=Z=\mathrm{diag}(1,-1)$ and $L=-K$; $K_B=L_B=0$ have orthogonal (zero) support but $\Phi(K+L)=\Phi(0)=0\ne2=\Phi(K)+\Phi(L)$. The proof on p. 65 uses that $\Pi^{K_B}\sigma\Pi^{K_B}$ is feasible for $K$, i.e. $\operatorname{supp}K\subseteq\mathcal H_A\otimes\operatorname{supp}K_B$, which holds for $K\ge0$; the only use (Proposition 4.6) is on positive operators. Excluded: the equality clause for non-positive Hermitian $K$ or $L$ (it also fails with only $K\ge0$: $K=|0\rangle\langle0|\otimes|0\rangle\langle0|$, $L=(|1\rangle\langle1|-|0\rangle\langle0|)\otimes|0\rangle\langle0|$)
--   - correction: viii: $\Phi(L\otimes K)=\Phi(L)\Phi(K)$ for Hermitian $L,K$ → $\Phi(L)\Phi(K)\le\Phi(L\otimes K)$ for all Hermitian $L,K$, and equality for Hermitian $L,K$ with $L\ge0$ or $K\ge0$; reason: false for two non-positive arguments: all systems one-dimensional, $L=K=-1$ gives $\Phi(L\otimes K)=\Phi(1)=1\ne0=\Phi(L)\Phi(K)$. The proof on p. 66 needs $\sigma_{B_1}\otimes\sigma_{B_2}$ primal feasible for $L\otimes K$, which holds when one factor is positive ($1\otimes\sigma_L\otimes1\otimes\sigma_K-L\otimes K=(1\otimes\sigma_L-L)\otimes(1\otimes\sigma_K)+L\otimes(1\otimes\sigma_K-K)$ for $L\ge0$); the dual product gives $\ge$ for all Hermitian arguments. Excluded: the equality (not the inequality) for pairs with neither factor positive semi-definite; equality still holds for some such pairs (e.g. $L=K=Z$ with $d_B=1$), but the failure set has no closed form in the terms of the source
--   - reading: vii: '$\Phi(\mathcal E[M])\le\Phi(M)$' for $\mathcal E$ from an extension system $C$ to $C'$ → $M\in\mathcal P(\mathcal H_{ABC})$ and $\Phi_{A|B}(\operatorname{tr}_{C'}\mathcal E[M])\le\Phi_{A|B}(\operatorname{tr}_CM)$; reason: the table's $M$ lives on $AB$ but $\mathcal E$ acts on $C$; the proof (p. 66) applies Lemma A.1, $\operatorname{tr}_C(\mathcal E[M])\le\operatorname{tr}_C(M)$, and monotonicity, i.e. $\Phi_{A|B}$ of the $AB$ marginals
--   - encoding: '$K_B$ and $L_B$ have orthogonal support' → $K_BL_B=0$; reason: for positive semi-definite $K_B,L_B$ the product vanishes iff the supports are orthogonal; same instances
--   - encoding: finite-dimensional Hilbert spaces $\mathcal H_A,\mathcal H_B$ and operators on them → `Matrix a a ℂ` for finite index types, bipartite index `a × b` (Kronecker order), partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`, operator inequality $X\le Y$ as `(Y - X).PosSemidef`; reason: Lean convention; same instances
--   - encoding: completely positive map (Definition 2.2), trace non-increasing ($\operatorname{tr}\mathcal E[M]\le\operatorname{tr}M$ on $\mathcal P$), sub-unital ($\mathcal F[1]\le 1$) → a finite family of Kraus operators $E_k$ with $\mathcal E[X]=\sum_k E_kXE_k^\dagger$ (`krausMap`), acting on one tensor factor as $1\otimes E_k$ (`onRight`) or $F_k\otimes 1$ (`onLeft`); `IsTraceNonIncreasing`, `IsSubUnital` state the thesis's defining inequalities; reason: Lemma 2.3 (p. 33): a map is a CPM iff it has a finite Kraus representation; same instances
--   - encoding: $\Phi(K)=\min\{\operatorname{tr}\sigma_B:\sigma_B\ge0,\ 1_A\otimes\sigma_B\ge K\}$ → `Phi K` = real `sInf` of the feasible values; reason: for Hermitian $K$ the feasible set is nonempty and bounded below by 0 and the minimum is attained, so the infimum is the thesis's minimum; every statement takes $K$ Hermitian
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Table 4.1, p. 66

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_dd.hex_1e.Def_TomamichelThesis_MinMax_Operators
import Definitions.hex_eb.hex_e4.Def_TomamichelThesis_MinMax_Entropies

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.MinMax

/-- **Table 4.1 (Properties of Φ)**, arXiv:1203.2142v2, p. 66, all eight properties of the SDP
functional `Φ_{A|B}(K) = min {tr σ_B : σ_B ≥ 0, 1_A ⊗ σ_B ≥ K}` for Hermitian `K, L` and
positive semi-definite `M`. Corrected: the equality clause of iii is stated for positive
semi-definite `K, L`, and the equality of viii for `L ≥ 0` or `K ≥ 0` (both fail for general
Hermitian arguments); the inequality `Φ(L)Φ(K) ≤ Φ(L ⊗ K)` of viii is stated for all Hermitian
`L, K`. In vii, `M ∈ P(H_ABC)` and `Φ = Φ_{A|B}` is evaluated on the `AB` marginals. -/
theorem table_4_1 :
    -- i. Multiplication with scalar
    (∀ {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
        (K : Matrix (a × b) (a × b) ℂ) (lam : ℝ), K.IsHermitian → 0 ≤ lam →
        Phi ((lam : ℂ) • K) = lam * Phi K) ∧
    -- ii. Monotonicity
    (∀ {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
        (K L : Matrix (a × b) (a × b) ℂ), K.IsHermitian → L.IsHermitian →
        (K - L).PosSemidef → Phi L ≤ Phi K) ∧
    -- iii. Sub-additivity
    (∀ {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
        (K L : Matrix (a × b) (a × b) ℂ), K.IsHermitian → L.IsHermitian →
        Phi (K + L) ≤ Phi K + Phi L) ∧
    -- iii. Equality for orthogonal supports of K_B and L_B (corrected: K, L ≥ 0)
    (∀ {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
        (K L : Matrix (a × b) (a × b) ℂ), K.PosSemidef → L.PosSemidef →
        WildeQIT.partialTraceLeft K * WildeQIT.partialTraceLeft L = 0 →
        Phi (K + L) = Phi K + Phi L) ∧
    -- iv. Convexity
    (∀ {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
        (K L : Matrix (a × b) (a × b) ℂ) (lam : ℝ), K.IsHermitian → L.IsHermitian →
        0 ≤ lam → lam ≤ 1 →
        Phi ((lam : ℂ) • K + ((1 - lam : ℝ) : ℂ) • L) ≤ lam * Phi K + (1 - lam) * Phi L) ∧
    -- v. Invariance under local isometries U : H_A → H_A', V : H_B → H_B'
    (∀ {a b a' b' : Type} [Fintype a] [Fintype b] [Fintype a'] [Fintype b']
        [DecidableEq a] [DecidableEq b] [DecidableEq a'] [DecidableEq b']
        (K : Matrix (a × b) (a × b) ℂ) (U : Matrix a' a ℂ) (V : Matrix b' b ℂ),
        K.IsHermitian → IsIsometry U → IsIsometry V →
        Phi ((U ⊗ₖ V) * K * (U ⊗ₖ V)ᴴ) = Phi K) ∧
    -- vi. Data processing: trace non-increasing CPM E from B to B'
    (∀ {a b b' κ : Type} [Fintype a] [Fintype b] [Fintype b'] [Fintype κ]
        [DecidableEq a] [DecidableEq b] [DecidableEq b']
        (M : Matrix (a × b) (a × b) ℂ) (E : κ → Matrix b' b ℂ),
        M.PosSemidef → IsTraceNonIncreasing E →
        Phi (krausMap (onRight (m := a) E) M) ≤ Phi M) ∧
    -- vi. Data processing: sub-unital CPM F from A to A'
    (∀ {a b a' κ : Type} [Fintype a] [Fintype b] [Fintype a'] [Fintype κ]
        [DecidableEq a] [DecidableEq b] [DecidableEq a']
        (M : Matrix (a × b) (a × b) ℂ) (F : κ → Matrix a' a ℂ),
        M.PosSemidef → IsSubUnital F →
        Phi (krausMap (onLeft (m := b) F) M) ≤ Phi M) ∧
    -- vii. Data processing on an extension C: trace non-increasing CPM E from C to C'
    (∀ {a b c c' κ : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype c'] [Fintype κ]
        [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq c']
        (M : Matrix ((a × b) × c) ((a × b) × c) ℂ) (E : κ → Matrix c' c ℂ),
        M.PosSemidef → IsTraceNonIncreasing E →
        Phi (WildeQIT.partialTraceRight (krausMap (onRight (m := a × b) E) M)) ≤
          Phi (WildeQIT.partialTraceRight M)) ∧
    -- viii. Tensor product, the inequality `Φ(L)Φ(K) ≤ Φ(L ⊗ K)` (holds for all Hermitian L, K)
    (∀ {a₁ b₁ a₂ b₂ : Type} [Fintype a₁] [Fintype b₁] [Fintype a₂] [Fintype b₂]
        [DecidableEq a₁] [DecidableEq b₁] [DecidableEq a₂] [DecidableEq b₂]
        (L : Matrix (a₁ × b₁) (a₁ × b₁) ℂ) (K : Matrix (a₂ × b₂) (a₂ × b₂) ℂ),
        L.IsHermitian → K.IsHermitian →
        Phi L * Phi K ≤ Phi (tensorAB L K)) ∧
    -- viii. Tensor product, equality (corrected: one factor positive semi-definite)
    (∀ {a₁ b₁ a₂ b₂ : Type} [Fintype a₁] [Fintype b₁] [Fintype a₂] [Fintype b₂]
        [DecidableEq a₁] [DecidableEq b₁] [DecidableEq a₂] [DecidableEq b₂]
        (L : Matrix (a₁ × b₁) (a₁ × b₁) ℂ) (K : Matrix (a₂ × b₂) (a₂ × b₂) ℂ),
        L.IsHermitian → K.IsHermitian → (L.PosSemidef ∨ K.PosSemidef) →
        Phi (tensorAB L K) = Phi L * Phi K) := by sorry

end TomamichelThesis.MinMax
