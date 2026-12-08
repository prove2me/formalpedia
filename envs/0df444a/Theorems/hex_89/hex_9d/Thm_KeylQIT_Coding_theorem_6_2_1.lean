-- Prove2me | Theorems.hex_89.hex_9d.Thm_KeylQIT_Coding_theorem_6_2_1
-- name    : KeylQIT.Coding.theorem_6_2_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:33:14.295486+00:00
-- url     : https://prove2.me/theorems/899d6879-6c0f-5552-a4a1-e9489a3ff1df
-- title:
--   Theorem 6.2.1 (Shannon) — the classical capacity of a classical channel T : C(Y) → C(X) is C_c(T) = sup_p I(p, T)
-- statement:
--   Let $X$, $Y$ be finite nonempty alphabets and $T:\mathcal C(Y)\to\mathcal C(X)$ a classical channel (Heisenberg picture) with transition probabilities $T_{xy}$, $(Tf)(x)=\sum_yT_{xy}f(y)$. Then its classical capacity is
--   $$C_c(T)=\sup_pI(p,T),\qquad I(p,T)=S(p)+S(q)-S(P)=\sum_{(x,y)}P_{xy}\log_2\frac{P_{xy}}{p_xq_y},$$
--   where the supremum is over all states $p\in\mathcal C^*(X)$ (probability vectors on $X$), $q_y=\sum_xT_{xy}p_x$, $P_{xy}=T_{xy}p_x$, and $S$ is the Shannon entropy in bits.
--
--   Notation (Keyl, Sections 6.1–6.2): $\mathcal H=\mathbb C^\iota$ for a finite nonempty index type; a channel $T:\mathcal A_1\to\mathcal A_2$ is a unital completely positive map in the Heisenberg picture and $T^*$ its Schrödinger dual, $\operatorname{tr}(T^*(\rho)A)=\operatorname{tr}(\rho\,T(A))$; $\|T\|_{cb}=\sup_n\|T\otimes\mathrm{Id}_n\|$ (6.1); $c\ge0$ is an achievable rate for an error quantity $\Delta(M,N)$ if $\Delta(M_j,N_j)\to0$ for all sequences with $M_j\to\infty$ and $\limsup_j N_j/M_j<c$ (Definition 6.1.1), and the capacity is the supremum of achievable rates in $[0,\infty]$; $C_c(T)=C(T,\mathcal C_2)$ uses $\Delta(T^{\otimes M},\mathcal C_2^{\otimes N})=\inf_{E,D}\|ET^{\otimes M}D-\mathrm{Id}\|_{cb}$ over all channels $E:\mathcal A_2^{\otimes M}\to\mathcal C_2^{\otimes N}$, $D:\mathcal C_2^{\otimes N}\to\mathcal A_1^{\otimes M}$ (6.2), (6.11), with $\mathcal C_d$ the diagonal matrices; entropies are in bits with $0\log0=0$.
--
--   Differences from the source:
--   - reading: p. 81: "T_xy … the probability to receive x ∈ X when y ∈ Y was sent"; p. 82: p ∈ C*(X) is the input ("x ∈ X was send"), q_y = ∑_x T_xy p_x, P_xy = T_xy p_x → input alphabet X, output alphabet Y, T_xy = (T δ_y)(x) = transitionProb T x y, q = outputDist, P = jointDist; reason: the theorem itself takes the supremum over p ∈ C*(X) and uses (6.21); for T : C(Y) → C(X) in the Heisenberg picture T* maps C*(X) to C*(Y), so X is the input; the sentence on p. 81 swaps the roles and is not used
--   - encoding: classical algebra C(X) of a finite alphabet, classical channel T : C(Y) → C(X) with transition probabilities T_xy → diagAlg X (diagonal matrices on ℂ^X, X a finite nonempty type), T : Matrix Y Y ℂ →ₗ[ℂ] Matrix X X ℂ with IsChannel (diagAlg Y) (diagAlg X) T, T_xy the (x, x) entry of T(δ_y); reason: C(X) is the algebra of diagonal matrices (p. 88); a linear map on C(Y) extends to the ambient matrix algebra and only its values on diagonal matrices enter; an empty alphabet has no states; same instances
--   - encoding: capacities in [0, ∞] (C(T, B) = ∞ allowed, p. 79), limsup N_j/M_j of real ratios → values in ℝ≥0∞; the ratio N_j/M_j is computed in ℝ≥0∞; reason: M_j → ∞, so only finitely many M_j = 0 and the limsup is unchanged; same instances
--   - encoding: sup_p I(p, T) over states p ∈ C*(X) → ⨆ p ∈ stdSimplex ℝ X, ENNReal.ofReal (mutualInfo p T); reason: I(p, T) ≥ 0 (it is a relative entropy), so ofReal loses nothing; same value
--   - encoding: entropies S(·) with log₂ (the capacity unit is bits, cf. (6.21)) → S(p) = (∑ Real.negMulLog p_x)/ln 2 and S(ρ) = Re tr(cfc Real.negMulLog ρ)/ln 2; reason: −t log₂ t = negMulLog t / ln 2 with 0 log 0 = 0, applied to the eigenvalues of the self-adjoint ρ; same values
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Theorem 6.2.1, p. 82

import Definitions.hex_9d.hex_b9.Def_KeylQIT_Coding_Capacities

open scoped ENNReal NNReal

namespace KeylQIT.Coding

/-- Keyl, arXiv:quant-ph/0202122v1, Theorem 6.2.1 (Shannon), p. 82: the classical capacity
`C_c(T) = C(T, C₂)` (Definition 6.1.1 with the cb-norm error (6.2)) of a classical communication
channel `T : C(Y) → C(X)` (Heisenberg picture, input alphabet `X`, output alphabet `Y`) is
`C_c(T) = sup_p I(p, T)`, the supremum over all states `p ∈ C*(X)` (probability vectors on `X`) of
the mutual information (6.21) in bits. -/
theorem theorem_6_2_1 {X Y : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (T : Matrix Y Y ℂ →ₗ[ℂ] Matrix X X ℂ) (hT : KeylQIT.Capacity.IsChannel (diagAlg Y) (diagAlg X) T) :
    KeylQIT.Capacity.classicalCapacity (diagAlg Y) (diagAlg X) T =
      ⨆ (p : X → ℝ) (_ : p ∈ stdSimplex ℝ X), ENNReal.ofReal (mutualInfo p T) := by sorry

end KeylQIT.Coding
