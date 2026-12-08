-- Prove2me | Theorems.hex_6e.hex_c2.Thm_TeleMetrology_eq_14
-- name    : TeleMetrology.eq_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:53.32498+00:00
-- url     : https://prove2.me/theorems/6ec28d4e-2c11-554b-b8af-0065a6e6452d
-- title:
--   Eq. (14): single-letter bounds $[1-\sqrt{\min\{1-F^{2n},nS\}}]/2\le p_{err}\le Q^n/2\le F^n/2$, finite and bosonic (corrected: jointly teleportation-covariant pair; product in $Q$)
-- statement:
--   With $F=F(\rho_{\mathcal E_0},\rho_{\mathcal E_1})$ the root fidelity of the Choi matrices, $Q=\inf_{s\in(0,1)}\operatorname{Tr}(\rho_{\mathcal E_0}^s\rho_{\mathcal E_1}^{1-s})$ their quantum Chernoff bound and $S=(\ln\sqrt2)\min\{S(\rho_{\mathcal E_0}\|\rho_{\mathcal E_1}),S(\rho_{\mathcal E_1}\|\rho_{\mathcal E_0})\}\in[0,\infty]$ (relative entropy in bits):
--
--   **(I) Finite dimension.** For $d\ge1$, jointly teleportation-covariant channels $\mathcal E_0,\mathcal E_1:\mathbb C^d\to\mathbb C^{d'}$ and every $n$,
--   $$\frac{1-\sqrt{\min\{1-F^{2n},nS\}}}2\le p_{err}\le\frac{Q^n}2\le\frac{F^n}2.$$
--   **(II) Bosonic.** For jointly displacement-covariant channels $\mathcal E_0,\mathcal E_1$ from $m$ to $m'$ modes and every $n$, with $F_\mu,Q_\mu,S_\mu$ the same functionals of $\rho^\mu_{\mathcal E_0},\rho^\mu_{\mathcal E_1}$ and $p_{err}$ over energy-bounded protocols,
--   $$\frac{1-\sqrt{\min\{1-(\limsup_\mu F_\mu)^{2n},\,n\liminf_\mu S_\mu\}}}2\le p_{err}\le\frac{(\liminf_\mu Q_\mu)^n}2\le\frac{(\liminf_\mu F_\mu)^n}2.$$
--
--   Differences from the source:
--   - correction: E_0, E_1 teleportation-covariant, each with its own correction unitaries (Eq. (2), p. 2) → jointly teleportation-covariant pair: for each U one V with E_k(UρU†) = V E_k(ρ) V† for k = 0 and k = 1 (IsJointlyTeleCovariant ![E₀, E₁]; IsJointlyDispCovariant for bosonic channels); reason: evidence: Eq. (12) (PDF 3) uses 'the same Choi decomposition of Eq. (6)', one Λ̄ for both channels, which needs the same teleportation corrections. Counterexample to the printed statement: on a qutrit, E_0 = id and E_1 = conjugation by diag(1, −1, −1) are each covariant; one use on (|0⟩+|1⟩)/√2 discriminates them perfectly (p_err = 0 at n = 1) while (13) gives (1 − √8/3)/2 > 0. Excluded cases: pairs whose correction unitaries differ; every pair the paper treats (Pauli, erasure, Gaussian channels with equal gain) satisfies the premise
--   - correction: Q := inf_s Tr(ρ^s_{E_0}, ρ^{1−s}_{E_1}) (comma inside the trace) → Q = inf_s Tr(ρ_{E_0}^s ρ_{E_1}^{1−s}) (product), qcbOp; reason: typo: Eq. (105) (PDF 17) defines Q_s(ρ, σ) := Tr(ρ^s σ^{1−s}); no case is excluded
--   - reading: Q = inf over s ∈ [0, 1] (Eq. (105)) → inf over the open interval s ∈ (0, 1); reason: PDF 19: the infimum 'can always be restricted to the open interval s ∈ (0, 1)', Q_s = 1 at the border points
--   - encoding: S(ρ‖σ) possibly infinite; √(min{1 − F^{2n}, nS}) → S in [0, ∞] (ℝ≥0∞), the minimum with the finite 1 − F^{2n} taken in [0, ∞] and then converted to a real number; reason: Lean convention; same values
--   - generalization: bosonic functionals as µ-limits F := lim_µ F_µ, Q := lim_µ Q_µ, S := lim_µ S_µ ('All these functionals are asymptotic for bosonic channels') → limsup_µ F_µ in the lower bound, liminf_µ S_µ, liminf_µ Q_µ and liminf_µ F_µ elsewhere, no existence assumption; reason: when the µ-limits exist these are the paper's functionals, so the statement specializes to the printed one
--   - reading: bosonic adaptive protocols with registers bounded in energy by N(n) (PDF 8), and Ī^n_θ including asymptotic protocols (PDF 11) → p_err over valid protocols energy-bounded for both channels (bperr), with a finite bound N for each of the two channels; reason: the paper's class (PDF 15); a common bound for two channels is the same as one bound for each
--   - encoding: qudit dimension d (implicitly ≥ 1) → hypothesis 0 < d; reason: at d = 0 there is no state, the protocol class is empty and the infimum or supremum takes a junk value
-- source:
--   S. Pirandola and C. Lupo, Ultimate Precision of Adaptive Noise Estimation, arXiv:1609.02160v3, Eq. (14), p. 4

import Mathlib
import Definitions.hex_98.hex_ba.Def_TeleMetrology_Finite
import Definitions.hex_a3.hex_2a.Def_TeleMetrology_Bosonic

open Filter Topology
open scoped ENNReal

namespace TeleMetrology

/-- **Eq. (14)**, p. 4 (arXiv:1609.02160v3): single-letter bounds for the adaptive
discrimination of jointly teleportation-covariant channels (the correction of Theorem 3),
`[1 − √(min{1 − F^{2n}, nS})]/2 ≤ p_err ≤ Qⁿ/2 ≤ Fⁿ/2`, with `F = F(ρ_{E₀}, ρ_{E₁})` the root
fidelity, `Q = inf_s Tr(ρ_{E₀}^s ρ_{E₁}^{1−s})` the quantum Chernoff bound (product, Eq. (105))
and `S = (ln √2) min{S(ρ_{E₀}‖ρ_{E₁}), S(ρ_{E₁}‖ρ_{E₀})}` (relative entropy in bits, possibly
`+∞`).

(I) *Finite dimension* (`d ≥ 1`), for every `n`.
(II) *Bosonic*, for every `n`, with the functionals of the Choi-approximating states
`ρ^µ_{E_k}` and asymptotic functionals taken as `limsup_µ F_µ` (lower bound), `liminf_µ S_µ`,
`liminf_µ Q_µ` and `liminf_µ F_µ`; when the µ-limits exist these are the paper's
`lim_µ` functionals. -/
theorem eq_14 :
    (∀ (d d' n : ℕ) (E₀ E₁ : Chan (Fin d) (Fin d')),
      0 < d → IsCPTP E₀ → IsCPTP E₁ → IsJointlyTeleCovariant ![E₀, E₁] →
      (1 - Real.sqrt (min (ENNReal.ofReal (1 - rootFidelity (choi E₀) (choi E₁) ^ (2 * n)))
          ((n : ℝ≥0∞) * (ENNReal.ofReal (Real.log (Real.sqrt 2)) *
            min (relEntOp (choi E₀) (choi E₁)) (relEntOp (choi E₁) (choi E₀))))).toReal) / 2 ≤
        perr E₀ E₁ n ∧
      perr E₀ E₁ n ≤ qcbOp (choi E₀) (choi E₁) ^ n / 2 ∧
      qcbOp (choi E₀) (choi E₁) ^ n / 2 ≤ rootFidelity (choi E₀) (choi E₁) ^ n / 2) ∧
    (∀ (m m' n : ℕ) (E₀ E₁ : ℕ → Matrix (Fock m') (Fock m) ℂ),
      IsKraus E₀ → IsKraus E₁ → IsJointlyDispCovariant ![E₀, E₁] →
      (1 - Real.sqrt (min
          (ENNReal.ofReal (1 - (limsup (fun mu => ENNReal.ofReal
            (fidOp (choiMu mu E₀) (choiMu mu E₁))) atTop).toReal ^ (2 * n)))
          ((n : ℝ≥0∞) * liminf (fun mu => ENNReal.ofReal (Real.log (Real.sqrt 2)) *
            min (relEntOp (choiMu mu E₀) (choiMu mu E₁))
              (relEntOp (choiMu mu E₁) (choiMu mu E₀))) atTop)).toReal) / 2 ≤
        bperr E₀ E₁ n ∧
      bperr E₀ E₁ n ≤
        (liminf (fun mu => ENNReal.ofReal (qcbOp (choiMu mu E₀) (choiMu mu E₁))) atTop).toReal ^ n
          / 2 ∧
      (liminf (fun mu => ENNReal.ofReal (qcbOp (choiMu mu E₀) (choiMu mu E₁))) atTop).toReal ^ n
          / 2 ≤
        (liminf (fun mu => ENNReal.ofReal (fidOp (choiMu mu E₀) (choiMu mu E₁))) atTop).toReal ^ n
          / 2) := by sorry

end TeleMetrology
