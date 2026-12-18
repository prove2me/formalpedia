-- Prove2me | Theorems.hex_70.hex_e1.Thm_AdvFTQC_HomProduct_theorem_A_1
-- name    : AdvFTQC.HomProduct.theorem_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T07:26:38.646712+00:00
-- url     : https://prove2.me/theorems/70e1811f-52ec-52fa-bc4e-247ed4f85e96
-- title:
--   Theorem A.1 (corrected: characteristic 2, parity-check shape, stabilizer-weight bound) — homological-product CSS codes $[[n^u,k^u,\ge((n-k)/2+1)^u]]_q$ with stabilizer weight at most $un$
-- statement:
--   Let $u,k,n,q_0,n'_1,\dots,n'_u\in\mathbb N$ with $k<n$ and $k\equiv n\pmod 2$, let $q_0\ge n$ be a prime power that is even (so $q_0$ is a power of 2), let $n'_1,\dots,n'_u\ge n$, and let $q=q_0^{\prod_{i\in[u]}n'_i}$. Let $F$ be the finite field with $q$ elements. Then there are parity-check matrices $H^i_X,H^i_Z\in F^{r_i\times n}$, $i\in[u]$, of full rank $r_i$, such that each $C^i=(\ker H^i_X,\ker H^i_Z)$ is a CSS non-subsystem code, and the single-sector homological product $C$ of $C^1,\dots,C^u$ (Definition A.2) is a CSS non-subsystem code ($C_X^\perp\subseteq C_Z$) of length $N=n^u$ with
--   - dimension $K=k^u$,
--   - distance $D=\min\{d_X,d_Z\}\ge\big(\tfrac{n-k}2+1\big)^u$, and
--   - stabilizer weight (the maximum number of nonzero entries in a row or column of $\partial$) at most $W=un$.
--
--   Differences from the source:
--   - correction: $q_0$ a prime power → $q_0$ an even prime power, i.e. a power of 2; reason: the codes are "constructed from homological products (see Definition A.2)", and Definition A.2 (p. 129) is stated only over fields of characteristic 2 ("we restrict attention to such products over fields of characteristic 2 to avoid signing issues"); in odd characteristic $\partial^2=2\sum_{i<j}I\otimes\partial^i\otimes\partial^j\otimes I\ne0$ in general, so $(\ker\partial^\top,\ker\partial)$ need not be a non-subsystem code and the object of the theorem is undefined; excluded cases: odd prime powers $q_0$.
--   - correction: parity-check matrices $H^i_X,H^i_Z\in\mathbb F_q^{\ell_i\times n_i}$ with $\dim C^i_X=\ell_i=\dim C^i_Z$ (Definition A.2) → $H^i_X,H^i_Z\in F^{r_i\times n}$ with a shared row count $r_i$ and full rank $r_i$; reason: a full-rank $\ell_i\times n_i$ matrix has kernel dimension $n_i-\ell_i$; in the proof (p. 131, $\ell_i=(n+k)/2$) the intended matrices have $(n-k)/2$ rows; no intended instance is excluded.
--   - reading: "there exists an explicit family of … codes" → for every parameter tuple and every field of size $q$, there exist parity-check matrices with the stated properties; reason: explicitness (the Reed–Solomon construction of Theorem 4.2) is not a mathematical property expressible in the statement.
--   - correction: "stabilizer weight $W=un$" → stabilizer weight $\le un$; reason: read as an equality the printed claim is false for every $u\ge2$: an entry $\partial[x,y]$ is nonzero only if $y$ differs from $x$ in at most one coordinate, so a row or column of $\partial$ has at most $u(n-1)+1<un$ nonzero entries (e.g. $u=2$, $n=3$, $k=1$, $q_0=4$: $W\le5<6$); the intended bound is supported by p. 129, which defines the stabilizer weight and says it "is at most $\sum_{i\in[u]}n_i$", and by the remark after the theorem ("stabilizer weight $W\le N^\epsilon$"); excluded cases: none.
--   - reading: $u,k\in\mathbb N$ → `u k : ℕ`, so $u=0$ and $k=0$ are included; reason: the paper does not say whether $0\in\mathbb N$ ("for $n\in\mathbb N$, $[n]=\{1,\dots,n\}$", p. 18); the statement is true in both corners ($u=0$: $N=K=1$, $D=1$, $W=0$; $k=0$: $K=0$ and $D=\infty$), and on positive $u,k$ it is the source's claim.
--   - encoding: "$N=n^u$" → coordinate set `Fin u → Fin n` with the conjunct `Fintype.card (Fin u → Fin n) = n ^ u`; reason: same length.
--   - encoding: $[[N,K,D]]_q$ → `dimension` (Definition 3.8) $=k^u$ and `distance` $=\min\{d_X,d_Z\}\ge((n-k)/2+1)^u$ in `ℕ∞`; $(n-k)/2$ is natural-number division, exact because $k<n$ and $k\equiv n\pmod 2$; reason: Definition 3.8; same values.
--   - encoding: $k\equiv n\pmod 2$ → `k % 2 = n % 2`; $q=q_0^{\prod_in'_i}$ and $\mathbb F_q$ → any finite field `F` with `Fintype.card F = q₀ ^ ∏ i, n' i`; reason: same instances (finite fields of a given size are isomorphic).
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Theorem A.1, p. 129 (proof p. 131)

import Mathlib
import Definitions.hex_5e.hex_bc.Def_AdvFTQC_HomProduct_CSSCodes
import Definitions.hex_4c.hex_61.Def_AdvFTQC_HomProduct_HomologicalProduct

namespace AdvFTQC.HomProduct

/-- Theorem A.1 (arXiv:2608.16857v2, p. 129), with the characteristic-2 repair. Let
`u, k, n, q₀, n'₁, …, n'_u ∈ ℕ` with `k < n`, `k ≡ n (mod 2)`, `q₀ ≥ n` a prime power that is
even (so `q₀` is a power of 2, as Definition A.2 requires characteristic 2), and `n'ᵢ ≥ n`, and
let `q = q₀^{∏ᵢ n'ᵢ}`. Then over the field `𝔽_q` there are full-rank parity-check matrices
`Hⁱ_X, Hⁱ_Z` (`i ∈ [u]`) with `n` columns defining CSS non-subsystem codes `Cⁱ`, whose
single-sector homological product `C` (Definition A.2) is a CSS non-subsystem code of length
`N = nᵘ` with dimension `K = kᵘ`, distance `D ≥ ((n − k)/2 + 1)ᵘ`, and stabilizer weight at
most `W = un` (the printed `W = un` is a bound: a row of `∂` has at most `u(n−1)+1` nonzero
entries). -/
theorem theorem_A_1 (u k n q₀ : ℕ) (n' : Fin u → ℕ) (hkn : k < n) (hpar : k % 2 = n % 2)
    (hq₀ : IsPrimePow q₀) (hq₀n : n ≤ q₀) (hn' : ∀ i, n ≤ n' i) (hq₀even : 2 ∣ q₀)
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = q₀ ^ ∏ i, n' i) :
    ∃ (r : Fin u → ℕ) (HX : ∀ i, Matrix (Fin (r i)) (Fin n) F)
      (HZ : ∀ i, Matrix (Fin (r i)) (Fin n) F),
      (∀ i, IsHomProductFactor (HX i) (HZ i)) ∧
      (homologicalProduct HX HZ).IsNonSubsystem ∧
      Fintype.card (∀ _ : Fin u, Fin n) = n ^ u ∧
      (homologicalProduct HX HZ).dimension = k ^ u ∧
      ((((n - k) / 2 + 1) ^ u : ℕ) : ℕ∞) ≤ (homologicalProduct HX HZ).distance ∧
      stabilizerWeight (homBoundary HX HZ) ≤ u * n := by sorry

end AdvFTQC.HomProduct
