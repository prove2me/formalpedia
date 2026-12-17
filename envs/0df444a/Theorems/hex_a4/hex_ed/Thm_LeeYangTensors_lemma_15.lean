-- Prove2me | Theorems.hex_a4.hex_ed.Thm_LeeYangTensors_lemma_15
-- name    : LeeYangTensors.lemma_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:13.348916+00:00
-- url     : https://prove2.me/theorems/a4ed2654-9c4e-5a80-9cc9-67f04ac153a1
-- title:
--   Lemma 15: $\max|A_1/A_0|=1$ on the closed unit polydisk (corrected: typo $t_3\to s_3$)
-- statement:
--   Let $m\ge1$ and let $\psi\in(\mathbb C^2)^{\otimes m}$ satisfy the symmetry $X^{\otimes m}|\psi\rangle=\sigma|\psi^*\rangle$ for a fixed sign $\sigma\in\{1,-1\}$ (Eq. (6)) and the strict dominance condition
--
--   $$
--   |\langle0^m|\psi\rangle|>\frac14\sum_{y\in\{0,1\}^m}|\langle y|\psi\rangle| . \tag{89}
--   $$
--
--   Write $f_\psi(s_1,\dots,s_m)=s_1A_1(s_2,\dots,s_m)+A_0(s_2,\dots,s_m)$ (Eq. (91)). Then $A_0$ has no zero on the closed unit polydisk $|s_2|,\dots,|s_m|\le1$ (Eq. (92)), and
--
--   $$
--   \max_{|s_2|,\dots,|s_m|\le1}\left|\frac{A_1(s_2,\dots,s_m)}{A_0(s_2,\dots,s_m)}\right|=1, \tag{98}
--   $$
--
--   that is, the quotient has modulus at most $1$ on the closed polydisk and modulus exactly $1$ at some point of it.
--
--   This is the key estimate in the proof of the Suzuki-Fisher criterion (Theorem 2) in the strict case.
--
--   **Formalization Note** $A_b$ is the generating polynomial of the slice of $\psi$ with first index $b$. For $m=1$ the polydisk is a single point and $A_0,A_1$ are the constants $\psi_0,\psi_1$.
--
--   Differences from the source:
--   - correction: denominator A0(s2, t3, …, sm) in (98) → A0(s2, s3, …, sm); reason: typo: t3 is a root coordinate from the surrounding proof; the lemma's own proof and its displayed maximum on p. 34 use s3
--   - reading: lemma stated inside the proof of Theorem 2, under (6) and the strict (89) → hypotheses (6) with a fixed sign σ ∈ {1, −1} and strict (89); reason: these are the standing assumptions of the proof in which the lemma is stated (pp. 32-33)
--   - reading: max over the closed polydisk of |A1/A0| = 1 → A0 ≠ 0 on the closed polydisk ∧ |A1/A0| ≤ 1 there ∧ equality at some point; reason: a maximum of the quotient presupposes A0 ≠ 0 on the closed polydisk (Eq. (92), established just before), and 'max = 1' means the bound is attained
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Lemma 15, Eq. (98), p. 33 (context Eqs. (6), (89), (91), (92), pp. 5, 32-33)

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic

open ComplexConjugate

namespace LeeYangTensors

theorem lemma_15 {k : ℕ} (ψ : Tensor (k + 1)) (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (h6 : ∀ x, ψ (flipBits x) = σ * conj (ψ x))
    (h89 : (1 / 4 : ℝ) * ∑ y, ‖ψ y‖ < ‖ψ 0‖) :
    (∀ s : Fin k → ℂ, (∀ a, ‖s a‖ ≤ 1) → genPoly (slice ψ 0) s ≠ 0) ∧
      (∀ s : Fin k → ℂ, (∀ a, ‖s a‖ ≤ 1) →
        ‖genPoly (slice ψ 1) s / genPoly (slice ψ 0) s‖ ≤ 1) ∧
      ∃ s : Fin k → ℂ, (∀ a, ‖s a‖ ≤ 1) ∧
        ‖genPoly (slice ψ 1) s / genPoly (slice ψ 0) s‖ = 1 := by sorry

end LeeYangTensors
