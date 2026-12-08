-- Prove2me | Theorems.hex_8a.hex_21.Thm_OneBitRenyi_theorem_2_1
-- name    : OneBitRenyi.theorem_2_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:29.27365+00:00
-- url     : https://prove2.me/theorems/8a219f1a-1248-5f02-8727-0519c6c939d6
-- title:
--   Theorem 2.1 — a common almost-one-bit gap $\log2-\varepsilon$ at every Rényi order in the Haar-orthogonal model
-- statement:
--   For every $0<\varepsilon<\log2$ there are integers $r,d\ge2$ such that, with $K=2rd$, the Haar-orthogonal model satisfies
--
--   $$
--   \Pr\Big[\log2-\varepsilon\le\inf_{p\in[0,\infty]}\Delta^\Omega_p(\Phi_N)\le\log\frac{K^2}{M_{r,K}}\Big]\longrightarrow1\qquad(N\to\infty).\qquad(10)
--   $$
--
--   Here $\log(K^2/M_{r,K})<\log2$, and the parameters can be chosen so that $K=O(\varepsilon^{-3})$ as $\varepsilon\downarrow0$. In particular, one finite-dimensional channel with a real Stinespring isometry and one Bell input give a gap of at least $\log2-\varepsilon$ simultaneously at every Rényi order. The Lean states this as: there are $r,d\ge2$, $m\ge1$ and a real orthogonal representation $\pi:G_{r,d}\to O(m)$ with $\Delta^\Omega_p(\Phi_\pi)\ge\log2-\varepsilon$ for all $p\in[0,\infty]$.
--
--   Differences from the source:
--   - generalization: $K=O(\varepsilon^{-3})$ as $\varepsilon\downarrow0$ → `∃ c > 0, ∀ ε ∈ (0, log 2)`, the chosen `r, d` satisfy `2rd ≤ c / ε^3`; reason: a bound uniform on $(0,\log2)$ implies the asymptotic one; the paper's choice (86) satisfies it ($K\varepsilon^3\le1.7\times10^4$ on the whole range, evidence/check_constants.py)
--   - encoding: $\Pr[\cdot]$ in the Haar-orthogonal model → the outer measure of the event under `haarModel r d N` (product of normalized Haar measures on `O(N)`); reason: no measurability side condition; equals the probability for the measurable events of the paper
--   - encoding: $c\le\inf_{p\in[0,\infty]}\Delta^\Omega_p$ → `∀ p : ℝ≥0∞, c ≤ bellGap p Φ`; reason: equivalent; no infimum default can carry the bound
--   - encoding: $\inf_{p\in[0,\infty]}\Delta^\Omega_p\le\log(K^2/M_{r,K})$ → `⨅ p : ℝ≥0∞, bellGap p Φ ≤ …` (real infimum); reason: $\Delta^\Omega_p\ge-2\log K$ on channels, so the set is bounded below and the real infimum is the true one
--   - encoding: $\pi_N$ of (5) as a representation of $G_{r,d}$ → `piN ω g` with entries $\prod_j\rho_j(g_j)_{x_j,y_j}$ on $(\mathbb R^N)^{\otimes r}$ indexed by `Fin r → Fin N`; reason: the homomorphic extension of (5); only the branch matrices enter $\Phi_N$
--   - encoding: “one finite-dimensional channel with a real Stinespring isometry and one Bell input” → some $\Phi_\pi$ with $\pi:G_{r,d}\to O(m)$, $m\ge1$, and the Bell input of (6); reason: $\Phi_\pi$ is the complementary channel of the real isometry $V_\pi$ (2), the channel family of the theorem
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Theorem 2.1, p. 5

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_fd.hex_e1.Def_OneBitRenyi_Channel
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model
import Definitions.hex_bb.hex_13.Def_OneBitRenyi_Haar

open Matrix MeasureTheory Filter Topology
open scoped ENNReal ComplexOrder

namespace OneBitRenyi

/-- **Theorem 2.1** (a common almost-one-bit gap), arXiv:2609.18747v1, p. 5. For every
`0 < ε < log 2` there are integers `r, d ≥ 2` such that, with `K = 2rd`, the Haar-orthogonal model
satisfies `Pr[log 2 − ε ≤ inf_{p ∈ [0,∞]} Δ^Ω_p(Φ_N) ≤ log(K²/M_{r,K})] → 1` as `N → ∞` (10); here
`log(K²/M_{r,K}) < log 2`, and the parameters can be chosen with `K = O(ε⁻³)` (one constant `c` for
all `ε ∈ (0, log 2)`). In particular, one finite-dimensional channel with a real Stinespring isometry
(`Φ_π` for a real orthogonal representation `π`) and one Bell input give a gap at least
`log 2 − ε` simultaneously at every Rényi order. -/
theorem theorem_2_1 :
    (∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < Real.log 2 →
      ∃ r d : ℕ, 2 ≤ r ∧ 2 ≤ d ∧ (2 * r * d : ℝ) ≤ c / ε ^ 3 ∧
        Real.log ((2 * r * d : ℝ) ^ 2 / Mrk r (2 * r * d)) < Real.log 2 ∧
        Tendsto (fun N => haarModel r d N
          {ω | (∀ p : ℝ≥0∞, Real.log 2 - ε ≤ bellGap p (chanRep (S r d) (piN ω))) ∧
            (⨅ p : ℝ≥0∞, bellGap p (chanRep (S r d) (piN ω))) ≤
              Real.log ((2 * r * d : ℝ) ^ 2 / Mrk r (2 * r * d))}) atTop (𝓝 1)) ∧
    (∀ ε : ℝ, 0 < ε → ε < Real.log 2 →
      ∃ r d : ℕ, 2 ≤ r ∧ 2 ≤ d ∧ ∃ m : ℕ, 0 < m ∧
        ∃ π : G r d →* Matrix.orthogonalGroup (Fin m) ℝ,
          ∀ p : ℝ≥0∞, Real.log 2 - ε ≤ bellGap p (chanRep (S r d) (fun g => (π g).1))) := by sorry

end OneBitRenyi
