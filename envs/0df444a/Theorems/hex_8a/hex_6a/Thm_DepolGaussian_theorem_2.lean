-- Prove2me | Theorems.hex_8a.hex_6a.Thm_DepolGaussian_theorem_2
-- name    : DepolGaussian.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:48:12.991008+00:00
-- url     : https://prove2.me/theorems/8a6a198d-7f27-5e2b-b203-c65fae5650cb
-- title:
--   Theorem 2: $\Phi^\eta_{M\to N}=\sum_{s=0}^N\pi_sC_{s\to N}\circ L_{M\to s}$ with the probability distribution $\pi_s$
-- statement:
--   Let $0<\eta\le1$ and $N$ a sector of $M$ with $p_N>0$ (every sector when $\eta<1$). Then
--   $$\Phi^\eta_{M\to N}=\sum_{s=0}^N\pi_s\,C_{s\to N}\circ L_{M\to s},\qquad \pi_s=\binom{N+1}{s+1}\frac{(2\eta)^{s+1}(1-\eta)^{N-s}}{(1+\eta)^{N+1}-(1-\eta)^{N+1}},\qquad(10),(11)$$
--   and $(\pi_s)_{s=0}^N$ is a probability distribution ($\pi_s\ge0$, $\sum_s\pi_s=1$).
--
--   Differences from the source:
--   - encoding: operators on Sym^n(C²) ⊂ (C²)^{⊗n} → matrices in the Dicke basis |D^n_0⟩,…,|D^n_n⟩ (Fin (n+1)), lifted to (C²)^{⊗n} by V X V† (symLift); reason: V : |k⟩ ↦ |D^n_k⟩ is an isometry onto Sym^n(C²); same operators
--   - encoding: Φ^η_{M→N} defined through the Schur–Weyl block of (7) via an unspecified identification Q_{M,N} ≅ Sym^N(C²) → condChannel: Φ^η_{M→N}(X) = (m_{M,N}/p_N) J_N† D_η^{⊗M}(X) J_N with the equivariant copy J_N φ = φ ⊗ |Ψ⁻⟩^{⊗(M−N)/2} of Q_{M,N}; reason: J_N is GL(2)-equivariant (g^{⊗M}J_N = det(g)^{(M−N)/2} J_N S_N(g)), so by Schur's lemma this is the normalized block of (7) for every equivariant identification; Theorem 1 asserts the block decomposition with it
--   - reading: no η range printed; formula (11) divides by (1+η)^{N+1} − (1−η)^{N+1} → 0 < η ≤ 1; reason: the denominator vanishes at η = 0; η = 1 is included
--   - encoding: 'the conditional channels' Φ^η_{M→N} = Ψ^η_{M→N}/p_N, defined when p_N > 0 (p. 13) → 0 < pN η M N; reason: excludes only the blocks η = 1, N < M on which Φ is undefined; automatic for η < 1
-- source:
--   arXiv:2609.39747v3, Theorem 2, p. 3

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits

set_option autoImplicit false

namespace DepolGaussian

/-- Theorem 2 (arXiv:2609.39747v3, p. 3; proved as Theorem II.9, pp. 14–15). For `η ∈ (0,1]`
and every sector `N` of `M` with `p_N > 0` (all sectors when `η < 1`), the conditional channel is
a mixture of loss-then-clone channels,
`Φ^η_{M→N} = ∑_{s=0}^N π_s C_{s→N} ∘ L_{M→s}`, and
`π_s = C(N+1,s+1)(2η)^{s+1}(1−η)^{N−s}/((1+η)^{N+1} − (1−η)^{N+1})` is a probability
distribution on `{0, …, N}`. -/
theorem theorem_2 (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (M N : ℕ) (hNM : N ≤ M)
    (hpar : N % 2 = M % 2) (hp : 0 < pN η M N) :
    (∀ X : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ,
      condChannel η M N X = ∑ s ∈ Finset.range (N + 1), (piS η N s : ℂ) • cloner s N (loss M s X)) ∧
    (∀ s ∈ Finset.range (N + 1), 0 ≤ piS η N s) ∧
    ∑ s ∈ Finset.range (N + 1), piS η N s = 1 := by sorry

end DepolGaussian
