-- Prove2me | Theorems.hex_99.hex_cc.Thm_TeleMetrology_theorem_3
-- name    : TeleMetrology.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:31:20.608097+00:00
-- url     : https://prove2.me/theorems/99cce342-4524-57a2-9a29-ccc67774f28e
-- title:
--   Theorem 3, Eq. (13): $p_{err}=[1-D(\rho^{\otimes n}_{\mathcal E_0},\rho^{\otimes n}_{\mathcal E_1})]/2$, finite (attained) and bosonic (corrected: jointly teleportation-covariant pair)
-- statement:
--   **(I) Finite dimension.** Let $d\ge1$ and let $\mathcal E_0,\mathcal E_1:\mathbb C^d\to\mathbb C^{d'}$ be channels that are jointly teleportation-covariant (one correction unitary for each Weyl operator, the same for both). For every $n$,
--   $$p_{err}=\frac{1-D(\rho_{\mathcal E_0}^{\otimes n},\rho_{\mathcal E_1}^{\otimes n})}2,$$
--   $p_{err}$ the infimum of Eq. (11) over all valid adaptive protocols with $n$ probings, and the infimum is attained by a valid protocol whose outputs are $\rho_{\mathcal E_0}^{\otimes n}$ and $\rho_{\mathcal E_1}^{\otimes n}$ (non-adaptive, maximally entangled probes).
--
--   **(II) Bosonic.** Let $\mathcal E_0,\mathcal E_1$ be channels from $m$ to $m'$ modes that are jointly displacement-covariant. For every $n$,
--   $$D\big(\rho^{\mu\,\otimes n}_{\mathcal E_0},\rho^{\mu\,\otimes n}_{\mathcal E_1}\big)\to1-2p_{err}\qquad(\mu\to\infty),$$
--   $p_{err}$ the infimum over valid protocols that are energy-bounded for both channels; i.e. $p_{err}=[1-\lim_\mu D(\rho^{\mu\otimes n}_{\mathcal E_0},\rho^{\mu\otimes n}_{\mathcal E_1})]/2$ and the limit exists.
--
--   Differences from the source:
--   - correction: E_0, E_1 teleportation-covariant, each with its own correction unitaries (Eq. (2), p. 2) → jointly teleportation-covariant pair: for each U one V with E_k(UρU†) = V E_k(ρ) V† for k = 0 and k = 1 (IsJointlyTeleCovariant ![E₀, E₁]; IsJointlyDispCovariant for bosonic channels); reason: evidence: Eq. (12) (PDF 3) uses 'the same Choi decomposition of Eq. (6)', one Λ̄ for both channels, which needs the same teleportation corrections. Counterexample to the printed statement: on a qutrit, E_0 = id and E_1 = conjugation by diag(1, −1, −1) are each covariant; one use on (|0⟩+|1⟩)/√2 discriminates them perfectly (p_err = 0 at n = 1) while (13) gives (1 − √8/3)/2 > 0. Excluded cases: pairs whose correction unitaries differ; every pair the paper treats (Pauli, erasure, Gaussian channels with equal gain) satisfies the premise
--   - reading: D = lim_µ D[ρ^{µ⊗n}_{E_0}, ρ^{µ⊗n}_{E_1}] for bosonic channels → Tendsto (µ ↦ D(ρ^{µ⊗n}_{E_0}, ρ^{µ⊗n}_{E_1})) atTop (𝓝 (1 − 2 p_err)), p_err over energy-bounded protocols; reason: the paper's asymptotic functional; the proof's sandwich (89)-(95) gives the existence of the limit, and energy-bounded protocols are the paper's class (PDF 15)
--   - encoding: adaptive protocol P = {Λ_0, …, Λ_n} with dynamic registers a, b (Fig. 1, Eq. (25)); outputs averaged over measurement outcomes → Protocol d d' n: arbitrary finite register types per round, initial state ρ0 of register plus first probe, CPTP maps Λ i, final CPTP map Λfin to an arbitrary finite output; Λ_n = Λfin ∘ Λ (n−1); reason: Lean convention; every protocol of the paper is one of these and conversely
--   - encoding: qudit dimension d (implicitly ≥ 1) → hypothesis 0 < d; reason: at d = 0 there is no state, the protocol class is empty and the infimum or supremum takes a junk value
-- source:
--   S. Pirandola and C. Lupo, Ultimate Precision of Adaptive Noise Estimation, arXiv:1609.02160v3, Theorem 3, p. 4

import Mathlib
import Definitions.hex_98.hex_ba.Def_TeleMetrology_Finite
import Definitions.hex_a3.hex_2a.Def_TeleMetrology_Bosonic

open Filter Topology
open scoped ENNReal

namespace TeleMetrology

/-- **Theorem 3**, Eq. (13), p. 4 (arXiv:1609.02160v3), with the joint teleportation-covariance
correction (one correction unitary for both channels).

(I) *Finite dimension.* For jointly teleportation-covariant channels `E₀, E₁ : ℂ^d → ℂ^{d'}`
(`d ≥ 1`) and every `n`, the minimum adaptive error probability is
`p_err = [1 − D(ρ_{E₀}^{⊗n}, ρ_{E₁}^{⊗n})]/2`, and the infimum is attained by the non-adaptive
protocol sending `n` maximally entangled probes (output `ρ_{E_k}^{⊗n}`).

(II) *Bosonic.* For jointly displacement-covariant channels `E₀, E₁` from `m` to `m'` modes and
every `n`, `D[ρ^{µ ⊗ n}_{E₀}, ρ^{µ ⊗ n}_{E₁}] → 1 − 2 p_err` as `µ → ∞` (`p_err` over
energy-bounded protocols), i.e. `p_err = [1 − lim_µ D(ρ^{µ ⊗ n}_{E₀}, ρ^{µ ⊗ n}_{E₁})]/2`. -/
theorem theorem_3 :
    (∀ (d d' n : ℕ) (E₀ E₁ : Chan (Fin d) (Fin d')),
      0 < d → IsCPTP E₀ → IsCPTP E₁ → IsJointlyTeleCovariant ![E₀, E₁] →
      perr E₀ E₁ n = (1 - traceDistance (tensorPow (choi E₀) n) (tensorPow (choi E₁) n)) / 2 ∧
      ∃ P : Protocol d d' n, P.IsValid ∧
        (∃ e : P.Out ≃ (Fin n → Fin d × Fin d'),
          P.output E₀ = (tensorPow (choi E₀) n).submatrix e e ∧
          P.output E₁ = (tensorPow (choi E₁) n).submatrix e e) ∧
        errProb P E₀ E₁ = perr E₀ E₁ n) ∧
    (∀ (m m' n : ℕ) (E₀ E₁ : ℕ → Matrix (Fock m') (Fock m) ℂ),
      IsKraus E₀ → IsKraus E₁ → IsJointlyDispCovariant ![E₀, E₁] →
      Tendsto
        (fun mu => traceDistOp (tensorPow (choiMu mu E₀) n) (tensorPow (choiMu mu E₁) n))
        atTop (𝓝 (1 - 2 * bperr E₀ E₁ n))) := by sorry

end TeleMetrology
