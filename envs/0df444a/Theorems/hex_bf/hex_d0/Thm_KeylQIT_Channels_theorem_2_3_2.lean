-- Prove2me | Theorems.hex_bf.hex_d0.Thm_KeylQIT_Channels_theorem_2_3_2
-- name    : KeylQIT.Channels.theorem_2_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:18:45.703387+00:00
-- url     : https://prove2.me/theorems/bfd0099c-01e1-57f9-8b90-0dd5f4a8e574
-- title:
--   Theorem 2.3.2 (Stinespring dilation theorem) — $T(A)=V^*(A\otimes\mathbb 1_K)V$; a minimal dilation exists, is unique up to unitary equivalence and has $\dim K\le d_1^2d_2$
-- statement:
--   Let $H_1,H_2$ be finite-dimensional Hilbert spaces, $H_1\ne0$, with $d_1=\dim H_1$, $d_2=\dim H_2$, and let $T:B(H_1)\to B(H_2)$ be completely positive (not necessarily unital). Then:
--
--   1. $T(A)=V^*(A\otimes\mathbb 1_K)V$ (2.15) for all $A\in B(H_1)$, for some finite-dimensional Hilbert space $K$ and some operator $V:H_2\to H_1\otimes K$;
--   2. $K$ and $V$ can be chosen such that the span of all $(A\otimes\mathbb 1)V\varphi$, $A\in B(H_1)$, $\varphi\in H_2$, is (dense in, i.e. equal to) $H_1\otimes K$ (a **minimal decomposition**);
--   3. the minimal decomposition is unique up to unitary equivalence: if $(K,V)$ and $(K',V')$ are both minimal decompositions of $T$, there is a unitary $W:K\to K'$ with $V'=(\mathbb 1\otimes W)V$;
--   4. every minimal $K$ satisfies $\dim K\le d_1^2d_2$.
--
--   Differences from the source:
--   - reading: Hilbert spaces H1, H2 of any finite dimension → H1 nonzero ([Nonempty n1]); H2 arbitrary (possibly 0); reason: the book takes H = ℂ^d (p. 12); if H1 = 0 then H1 ⊗ K = 0 for every K, so every (K, V) is minimal and clauses 3 and 4 (unitary K → K′, dim K ≤ d1²d2 = 0) fail for K ≠ 0; this is the only excluded case
--   - reading: "unique (up to unitary equivalence)" → for two minimal dilations (K, V), (K′, V′) there is W : K → K′ with W*W = 1, WW* = 1 and V′ = (1 ⊗ W)V; reason: the standard meaning of unitary equivalence of Stinespring dilations; the book does not spell it out
--   - encoding: span of all (A ⊗ 1)Vφ dense in H1 ⊗ K → Submodule.span of these vectors = ⊤; reason: every subspace of a finite-dimensional space is closed, so dense means equal; same instances
--   - encoding: finite-dimensional Hilbert spaces H, K, … (p. 12: "we can choose H = C^d") → ℂ^n for a finite index type n (Fintype n); H ⊗ K = ℂ^(n × m); operators are matrices, V* is the conjugate transpose; reason: every finite-dimensional Hilbert space is unitarily isomorphic to some ℂ^n; same instances
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Theorem 2.3.2, p. 20

import Mathlib
import Definitions.hex_88.hex_53.Def_KeylQIT_Channels_IsCompletelyPositive
import Definitions.hex_88.hex_f4.Def_KeylQIT_Channels_IsStinespringDilation

open scoped Matrix Kronecker

namespace KeylQIT.Channels

/-- **Theorem 2.3.2 (Stinespring dilation theorem)**, Keyl, *Fundamentals of Quantum Information
Theory*, arXiv:quant-ph/0202122v1, p. 20. Let `T : B(H₁) → B(H₂)` be completely positive, with
`H₁ = ℂ^{n1}` nonzero and `H₂ = ℂ^{n2}` (Heisenberg picture; `T` need not be unital).

1. `T(A) = V*(A ⊗ 1_K)V` (2.15) for some Hilbert space `K = ℂ^k` and `V : H₂ → H₁ ⊗ K`;
2. `K` and `V` can be chosen minimal: the vectors `(A ⊗ 1)Vφ` span `H₁ ⊗ K`;
3. the minimal decomposition is unique up to unitary equivalence: for two minimal ones
   `(K, V)`, `(K', V')` there is a unitary `W : K → K'` with `V' = (1 ⊗ W)V`;
4. every minimal `K` satisfies `dim K ≤ d₁² d₂`, `d_i = dim H_i`. -/
theorem theorem_2_3_2 {n1 n2 : Type} [Fintype n1] [DecidableEq n1] [Nonempty n1]
    [Fintype n2] [DecidableEq n2]
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) (hT : IsCompletelyPositive T) :
    (∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (V : Matrix (n1 × k) n2 ℂ),
      IsStinespringDilation T V) ∧
    (∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (V : Matrix (n1 × k) n2 ℂ),
      IsStinespringDilation T V ∧ IsMinimalDilation V) ∧
    (∀ (k k' : Type) [Fintype k] [DecidableEq k] [Fintype k'] [DecidableEq k']
      (V : Matrix (n1 × k) n2 ℂ) (V' : Matrix (n1 × k') n2 ℂ),
      IsStinespringDilation T V → IsMinimalDilation V →
      IsStinespringDilation T V' → IsMinimalDilation V' →
      ∃ W : Matrix k' k ℂ, Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
        V' = ((1 : Matrix n1 n1 ℂ) ⊗ₖ W) * V) ∧
    (∀ (k : Type) [Fintype k] [DecidableEq k] (V : Matrix (n1 × k) n2 ℂ),
      IsStinespringDilation T V → IsMinimalDilation V →
      Fintype.card k ≤ Fintype.card n1 ^ 2 * Fintype.card n2) := by sorry

end KeylQIT.Channels
