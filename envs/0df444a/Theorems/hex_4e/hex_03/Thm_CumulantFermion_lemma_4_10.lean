-- Prove2me | Theorems.hex_4e.hex_03.Thm_CumulantFermion_lemma_4_10
-- name    : CumulantFermion.lemma_4_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:42:23.068289+00:00
-- url     : https://prove2.me/theorems/4e03748d-6ff8-5a8e-a73b-81cade8361b5
-- title:
--   Lemma 4.10 — Green's function: the matrix representation $g_\tau=-1_{\tau<0}e^{-\tau h}(1+e^{\beta h})^{-1}+1_{\tau\ge0}e^{-\tau h}(1+e^{-\beta h})^{-1}$ and Eq. (77)
-- statement:
--   For every finite mode set $\Omega$, Hermitian $h$, $\beta\ge0$, real $\tau$ and modes $a,b$, the Green's function of Definition 2 equals the matrix formula: $g_\tau(a,b)=\big(-1_{\tau<0}e^{-\tau h}(1+e^{\beta h})^{-1}+1_{\tau\ge0}e^{-\tau h}(1+e^{-\beta h})^{-1}\big)_{ab}$. Moreover $\langle\psi_b^\dagger\psi_a\rangle_0=((1+e^{\beta h})^{-1})_{ab}$ (Eq. (77)).
--
--   Differences from the source:
--   - generalization: Ω = Λ × {↑,↓} for a finite lattice Λ ⊂ ℤ^d, N = |Ω| → any finite mode type Ω, N = Fintype.card Ω; reason: the statement uses no lattice structure; Ω = Λ × {↑,↓} is the special case
--   - encoding: fermionic Fock space with CAR operators ψ_a, ψ_a† on Ω → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2, the mode a placed at position Fintype.equivFin Ω a; reason: every ordering of the modes gives a unitarily equivalent CAR representation; traces, Gibbs expectations and Green's functions are unchanged
--   - generalization: the matrix representation of g_τ → also Eq. (77), ⟨ψ_b†ψ_a⟩₀ = ((1+e^{βh})^{−1})_{ab}, as a second conjunct; reason: Eq. (77) is the step of the proof (p. 50) that the corrections of Lemma 4.11 and Theorem 4.4 rely on; the source's claim is the first conjunct
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Lemma 4.10, p. 49

import Definitions.hex_af.hex_3d.Def_CumulantFermion_Green

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

/-- **Lemma 4.10** (Green's function). For every Hermitian `h`, `β ≥ 0`, real `τ` and modes `a, b`, the
operator Green's function of Definition 2 equals the matrix formula
`g_τ = −1_{τ<0} e^{−τh}(1 + e^{βh})^{−1} + 1_{τ≥0} e^{−τh}(1 + e^{−βh})^{−1}`; moreover
`⟨ψ_b† ψ_a⟩₀ = ((1 + e^{βh})^{−1})_{ab}` (Eq. (77)) (arXiv:2512.12010v2, Lemma 4.10, p. 49; Eq. (77), p. 50). -/
theorem lemma_4_10 {Ω : Type} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian)
    (β : ℝ) (hβ : 0 ≤ β) :
    (∀ (τ : ℝ) (a b : Ω), green β h τ a b = greenMat β h τ a b) ∧
      ∀ a b : Ω, expect0 β h (cre b * ann a) = (1 + NormedSpace.exp ((β : ℂ) • h))⁻¹ a b := by sorry

end CumulantFermion
