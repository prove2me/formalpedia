-- Prove2me | Theorems.hex_d2.hex_d4.Thm_DaviesMFHeis_lemma_E_1
-- name    : DaviesMFHeis.lemma_E_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:28.064739+00:00
-- url     : https://prove2.me/theorems/d2d4191d-a35e-51a8-9df3-f6eb04c13080
-- title:
--   Lemma E.1 — unitary freedom of jump operators: $A_a=\sum_bU_{ab}B_b$ gives $\mathcal L_{\{A_a\}}=\mathcal L_{\{B_b\}}$
-- statement:
--   **Lemma E.1 (unitary freedom of jump operators).** Let $H$ be Hermitian, $\gamma$ a weight, and $\{A_a\}_{a\in J}$, $\{B_b\}_{b\in J}$ two finite families of jump operators related by a unitary matrix $U=[U_{ab}]$:
--
--   $$A_a=\sum_b U_{ab}B_b .$$
--
--   Then the Davies generators coincide: $\mathcal L_{\{A_a\}}=\mathcal L_{\{B_b\}}$.
--
--   It is the tool used to extract the $SU(2)$ group mixer from $\mathcal L_{\rm loc}$ (Proposition 3.13).
--
--   Differences from the source:
--   - generalization: Davies generators with the paper's weight γ_M → any real weight γ; reason: the proof is the same for every γ; γ_M is a special case
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma E.1, p. 49

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Lemma E.1** (p. 49). If `A_a = ∑_b U_{ab} B_b` for a unitary matrix `U`, then
`L_{{A_a}} = L_{{B_b}}`. -/
theorem lemma_E_1 {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (γ : ℝ → ℝ) {J : Type} [Fintype J] [DecidableEq J] (A B : J → Matrix ι ι ℂ)
    (U : Matrix J J ℂ) (hU : U ∈ Matrix.unitaryGroup J ℂ) (hAB : ∀ a, A a = ∑ b, U a b • B b) :
    daviesGen hH γ A = daviesGen hH γ B := by sorry

end DaviesMFHeis
