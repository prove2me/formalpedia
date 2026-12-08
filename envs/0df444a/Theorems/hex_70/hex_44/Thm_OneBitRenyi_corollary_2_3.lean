-- Prove2me | Theorems.hex_70.hex_44.Thm_OneBitRenyi_corollary_2_3
-- name    : OneBitRenyi.corollary_2_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:51.962371+00:00
-- url     : https://prove2.me/theorems/7044734d-ae13-5671-a5d0-da207e5eb602
-- title:
--   Corollary 2.3 — non-random existence: strongly convergent real orthogonal representations with the common gap (13)
-- statement:
--   For every $0<\varepsilon<\log2$, the parameters $r,d,K$ of Theorem 2.1 also admit real orthogonal representations $\pi_n:G_{r,d}\to O(m_n)$ that strongly converge to the regular representation and satisfy, for every sufficiently large $n$,
--
--   $$
--   \log2-\varepsilon\le\inf_{p\in[0,\infty]}\Delta^\Omega_p(\Phi_{\pi_n})\le\log\frac{K^2}{M_{r,K}}<\log2.\qquad(13)
--   $$
--
--   The output dimension remains $K=O(\varepsilon^{-3})$. At $r=2$, $d=80$, a strongly convergent real representation sequence also satisfies $\inf_p\Delta^\Omega_p(\Phi_{\pi_n})\ge\gamma_{320}$ for every sufficiently large term.
--
--   The Lean states, for each $\varepsilon$, one pair $(r,d)$ with $2rd\le c\,\varepsilon^{-3}$ (one constant $c$ for all $\varepsilon$). For that pair, the Haar statement (10) of Theorem 2.1 holds, and a strongly convergent sequence satisfying (13) eventually exists. A second clause gives a strongly convergent sequence for $G_{2,80}$ with gap at least $\gamma_{320}$ eventually.
--
--   Differences from the source:
--   - generalization: $K=O(\varepsilon^{-3})$ as $\varepsilon\downarrow0$ → `∃ c > 0, ∀ ε ∈ (0, log 2)`, the chosen `r, d` satisfy `2rd ≤ c / ε^3`; reason: a bound uniform on $(0,\log2)$ implies the asymptotic one; the paper's choice (86) satisfies it ($K\varepsilon^3\le1.7\times10^4$ on the whole range, evidence/check_constants.py)
--   - reading: “the parameters $r,d,K$ in Theorem 2.1” → the same `r, d` satisfy the Haar statement (10) and admit the sequence; reason: the corollary reuses the parameters for which Theorem 2.1 holds (proof, p. 27: “Fix r, d as in (86)”)
--   - reading: “a strongly convergent real representation sequence also satisfies the bound γ_320” → there exists a strongly convergent real sequence for $G_{2,80}$ with $\Delta^\Omega_p\ge\gamma_{320}$ eventually; reason: matches “admit a sequence” in the first sentence and carries the Magee–Thomas existence; the proof (p. 28) shows it for the sequence it constructs
--   - encoding: strong convergence of real orthogonal $\pi_n$ → `StronglyConverges` of the complexified matrices; reason: Definition 3.4 applied to $O(m_n)\subset U(m_n)$, as in Lemma 3.7
--   - encoding: $\Pr[\cdot]$ in the Haar-orthogonal model → the outer measure of the event under `haarModel r d N` (product of normalized Haar measures on `O(N)`); reason: no measurability side condition; equals the probability for the measurable events of the paper
--   - encoding: $c\le\inf_{p\in[0,\infty]}\Delta^\Omega_p$ → `∀ p : ℝ≥0∞, c ≤ bellGap p Φ`; reason: equivalent; no infimum default can carry the bound
--   - encoding: $\inf_{p\in[0,\infty]}\Delta^\Omega_p\le\log(K^2/M_{r,K})$ → `⨅ p : ℝ≥0∞, bellGap p Φ ≤ …` (real infimum); reason: $\Delta^\Omega_p\ge-2\log K$ on channels, so the set is bounded below and the real infimum is the true one
--   - encoding: $\pi_N$ of (5) as a representation of $G_{r,d}$ → `piN ω g` with entries $\prod_j\rho_j(g_j)_{x_j,y_j}$ on $(\mathbb R^N)^{\otimes r}$ indexed by `Fin r → Fin N`; reason: the homomorphic extension of (5); only the branch matrices enter $\Phi_N$
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Corollary 2.3, p. 5

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_fd.hex_e1.Def_OneBitRenyi_Channel
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model
import Definitions.hex_79.hex_3f.Def_OneBitRenyi_Regular
import Definitions.hex_bb.hex_13.Def_OneBitRenyi_Haar

open Matrix MeasureTheory Filter Topology
open scoped ENNReal ComplexOrder

namespace OneBitRenyi

/-- **Corollary 2.3** (non-random existence via right-angled Artin groups), arXiv:2609.18747v1,
p. 5. For every `0 < ε < log 2`, the parameters `r, d, K = 2rd` of Theorem 2.1 (those for which (10)
holds in the Haar-orthogonal model, with `K = O(ε⁻³)`, one constant for all `ε`) also admit a
sequence of real orthogonal representations `π_n : G_{r,d} → O(m_n)` strongly converging to the
regular representation such that, for every sufficiently large `n`,
`log 2 − ε ≤ inf_{p ∈ [0,∞]} Δ^Ω_p(Φ_{π_n}) ≤ log(K²/M_{r,K}) < log 2` (13). At `r = 2`, `d = 80`,
a strongly convergent real representation sequence satisfies `inf_p Δ^Ω_p(Φ_{π_n}) ≥ γ_320` for every
sufficiently large term. -/
theorem corollary_2_3 :
    (∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < Real.log 2 →
      ∃ r d : ℕ, 2 ≤ r ∧ 2 ≤ d ∧ (2 * r * d : ℝ) ≤ c / ε ^ 3 ∧
        Tendsto (fun N => haarModel r d N
          {ω | (∀ p : ℝ≥0∞, Real.log 2 - ε ≤ bellGap p (chanRep (S r d) (piN ω))) ∧
            (⨅ p : ℝ≥0∞, bellGap p (chanRep (S r d) (piN ω))) ≤
              Real.log ((2 * r * d : ℝ) ^ 2 / Mrk r (2 * r * d))}) atTop (𝓝 1) ∧
        ∃ (m : ℕ → ℕ) (π : ∀ n, G r d →* Matrix.orthogonalGroup (Fin (m n)) ℝ),
          StronglyConverges (fun n g => cplx (π n g).1) ∧
          ∀ᶠ n in atTop,
            (∀ p : ℝ≥0∞, Real.log 2 - ε ≤ bellGap p (chanRep (S r d) (fun g => (π n g).1))) ∧
            (⨅ p : ℝ≥0∞, bellGap p (chanRep (S r d) (fun g => (π n g).1))) ≤
              Real.log ((2 * r * d : ℝ) ^ 2 / Mrk r (2 * r * d)) ∧
            Real.log ((2 * r * d : ℝ) ^ 2 / Mrk r (2 * r * d)) < Real.log 2) ∧
    (∃ (m : ℕ → ℕ) (π : ∀ n, G 2 80 →* Matrix.orthogonalGroup (Fin (m n)) ℝ),
      StronglyConverges (fun n g => cplx (π n g).1) ∧
      ∀ᶠ n in atTop,
        ∀ p : ℝ≥0∞, gamma320 ≤ bellGap p (chanRep (S 2 80) (fun g => (π n g).1))) := by sorry

end OneBitRenyi
