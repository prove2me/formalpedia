-- Prove2me | Theorems.hex_52.hex_25.Thm_HighUncertHT_Game_eq_32
-- name    : HighUncertHT.Game.eq_32
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:45:42.675163+00:00
-- url     : https://prove2.me/theorems/522588a9-32de-5c46-828b-9f1179e3fe09
-- title:
--   Fourth-moment maximal bound for increments of centered job sizes (eq. (32))
-- statement:
--   This is the fourth-moment estimate (32) used in the proof of Lemma 7 (uniform $C$-tightness of the centered arrival processes), stated for the unscaled partial sums.
--
--   Fix the $n$-th system and an admissible control $a^n$ of the adversary. For a job type $\ell$ write $J^{\ell n}_k$ for the size of the $k$-th type-$\ell$ job, $\xi^{\ell n}_k$ for the mean of the distribution $\pi^{\ell n}_k\in\Pi^{\ell n}$ chosen for it, and $\bar J^{\ell n}_k=J^{\ell n}_k-\xi^{\ell n}_k$ for the centered job size. Then there is a constant $c$, depending only on the model (through the uniform fourth-moment bound of Assumption 1.1 and the uniform bound on the variances), such that for every $n$, every control $a^n$, every type $\ell$, and all integers $s,K\ge0$,
--
--   $$
--   \mathbb E\Big[\max_{0\le m\le K}\Big|\sum_{k=s+1}^{s+m}\bar J^{\ell n}_k\Big|^4\Big]\le c\,(K+1)^2 .
--   $$
--
--   After diffusion scaling $\hat X^{\ell n}_t=n^{-1/2}\sum_{k\le nt}\bar J^{\ell n}_k$ this is the bound $\mathbb E[\sup_{t\in\Delta t_i}|\hat X^n_t-\hat X^n_{t_i}|^4]\le c\,n^{-2}(n\delta+1)^2$ of (32), which controls the modulus of continuity of $\hat X^{\ell n}$ uniformly over strategies and controls; it is the key input for the snapshot principle (Lemma 4) and for Lemma 5.
--
--   **Formalization Note** The control is encoded by its feedback map; `(f.ctrlPath ω i).2 ℓ` is $J^{\ell n}_{i+1}$ and `mean ((f.ctrlPath ω i).1 ℓ)` is $\xi^{\ell n}_{i+1}$. The expectation is a lower Lebesgue integral in $[0,\infty]$.
-- source:
--   Atar, Castiel, Shadmi, Scheduling in the High-Uncertainty Heavy Traffic Regime, arXiv:2204.05733v1, proof of Lemma 7, p. 20, eq. (32)

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_b7.hex_8d.Def_HighUncertHT_Game_Control

namespace HighUncertHT.Game

open MeasureTheory

/-- Fourth-moment maximal inequality for increments of the centered job-size sums (the discrete
form of (32), proof of Lemma 7, p. 20): there is a constant `c`, independent of `n`, of the control
and of the window, such that for every window `[s, s + K]` of arrival indices,
`E[max_{m ≤ K} |Σ_{s ≤ i < s+m} (J_{i+1} - ξ_{i+1})|⁴] ≤ c (K + 1)²`. -/
theorem eq_32 {L : ℕ} (S : Setting L) :
    ∃ c : ℝ, ∀ (n : ℕ) (f : AdversaryControl S n) (ℓ : Fin L) (s K : ℕ),
      ∫⁻ ω, ENNReal.ofReal (((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
        (fun m => |∑ i ∈ Finset.Ico s (s + m),
          ((f.ctrlPath ω i).2 ℓ - mean ((f.ctrlPath ω i).1 ℓ))|)) ^ 4) ∂(f.law)
        ≤ ENNReal.ofReal (c * ((K : ℝ) + 1) ^ 2) := by sorry

end HighUncertHT.Game
