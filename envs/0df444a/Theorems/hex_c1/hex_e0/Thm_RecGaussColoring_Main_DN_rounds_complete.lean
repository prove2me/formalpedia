-- Prove2me | Theorems.hex_c1.hex_e0.Thm_RecGaussColoring_Main_DN_rounds_complete
-- name    : RecGaussColoring.Main.DN.rounds_complete
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:02:47.171051+00:00
-- url     : https://prove2.me/theorems/c1e0dd22-0568-5df5-8aca-f8daef5f59a2
-- title:
--   The outer loop makes progress within a constant number of rounds
-- statement:
--   Throughout, $\mathrm{alg}_P$ and its subroutines are the algorithm of the definition file `Def_RecGaussColoring_Main_DN_Alg` (KTY24, Algorithms 1–4, with Blum's subroutines and integer thresholds); $kk=\lfloor n^{a_{\mathrm{out}}/Q}\rfloor$ is the progress target and $\Psi=\lfloor n^{a_\Psi/Q}\rfloor$ Blum's parameter.
--
--   Let $\tfrac12<\beta<1$, $\tfrac{1-\beta}2<\theta'<\tfrac14$ and $l\in\mathbb N$ with $4/(l+1)<2\beta-1$. There are $\zeta,\eta>0$, a number of rounds $R$ and $n_0$ such that: for all $P$ and graphs on $n\ge n_0$ vertices satisfying the global conditions with
--   $$n^{\theta'}\le kk\le n^{\theta'+\eta},\qquad n^{1-2\theta'-2\eta}\le\Psi\le n^{1-2\theta'},$$
--   every real $\Delta\in[n^\beta,n]$ and every regular two-level structure $(S,T,\delta)$ with root $r_0$ and parameter $\Delta n^{-\zeta}$ such that $\delta\ge\Delta^2kk\,n^{-\zeta}/n^{1+1/(l+1)}$ and $|T|\le n^{1+1/(l+1)+\zeta}/kk$, at most $R$ outer rounds started from $(S,T,\delta)$ return an output (they do not fail).
--
--   This is the outer-loop calculus of KTY24 Theorem 16: with $\gamma=(\beta+2\theta'-1)/2>0$ one has $\Delta_j/\Psi\ge n^{2\gamma-O(j\zeta)}$, the preconditions of each round hold, $|T_j|$ approaches $\Psi$ doubly exponentially, and progress is forced after a constant number of rounds.
-- source:
--   Kawarabayashi–Thorup–Yoneda, Better coloring of 3-colorable graphs, arXiv:2406.00357 (2024), §6, Theorem 16 (fixed-gap form)

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN

open RecGaussColoring.Main

theorem rounds_complete (β θ' : ℝ) (l : ℕ) (hβ : 1 / 2 < β) (hβ1 : β < 1)
    (hθ : (1 - β) / 2 < θ') (hθ1 : θ' < 1 / 4) (hl : 4 / ((l : ℝ) + 1) < 2 * β - 1) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ R n₀ : ℕ, ∀ (P : Prm) (I : Graph3), n₀ ≤ I.n → GlobalOK P I →
      (I.n : ℝ) ^ θ' ≤ (P.kk I.n : ℝ) → (P.kk I.n : ℝ) ≤ (I.n : ℝ) ^ (θ' + η) →
      (I.n : ℝ) ^ (1 - 2 * θ' - 2 * η) ≤ (P.psi I.n : ℝ) → (P.psi I.n : ℝ) ≤ (I.n : ℝ) ^ (1 - 2 * θ') →
      ∀ Δ : ℝ, (I.n : ℝ) ^ β ≤ Δ → Δ ≤ (I.n : ℝ) →
      ∀ (r0 : Fin I.n) (S T : Finset (Fin I.n)) (δ : ℚ),
        RoundCore I r0 S T δ (Δ * (I.n : ℝ) ^ (-ζ)) →
        Δ ^ 2 * (P.kk I.n : ℝ) * (I.n : ℝ) ^ (-ζ) / (I.n : ℝ) ^ (1 + 1 / ((l : ℝ) + 1)) ≤ (δ : ℝ) →
        (T.card : ℝ) ≤ (I.n : ℝ) ^ (1 + 1 / ((l : ℝ) + 1) + ζ) / (P.kk I.n : ℝ) →
        rounds I P r0 R S T δ ≠ none := by sorry

end RecGaussColoring.Main.DN
