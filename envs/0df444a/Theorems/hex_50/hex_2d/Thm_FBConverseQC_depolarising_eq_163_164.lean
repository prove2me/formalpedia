-- Prove2me | Theorems.hex_50.hex_2d.Thm_FBConverseQC_depolarising_eq_163_164
-- name    : FBConverseQC.depolarising_eq_163_164
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:27:42.068412+00:00
-- url     : https://prove2.me/theorems/502d1ce7-ace7-54ff-8be2-9849b5356102
-- title:
--   Depolarising channel, Eqs. (163)-(164): the optimised bound for $\mathcal D^{\otimes n}$ is a binary classical hypothesis test
-- statement:
--   For $d\ge1$, $p\in[0,1]$, $n\ge1$, $\epsilon\in[0,1]$ and the $d$-dimensional depolarising channel $\mathcal D(\tau)=(1-p)\tau+p\mathrm{Tr}(\tau)1/d$:
--   (a) $\inf_{\rho\in\mathrm{states}(A^n)}\beta^{\mathbf{ALL}}_\epsilon(\mathcal D^{\otimes n},\rho)=\beta^{\mathbf{ALL}}_\epsilon\big(\phi(p)^{\otimes n}_{\tilde A^nB^n}\,\|\,\mu_{\tilde A^n}\mu_{B^n}\big)$ with $\phi(p)=\mathcal D[\Phi_{\tilde AA}/d]$ and $\mu_{\tilde A^n}\mu_{B^n}=1/d^{2n}$, i.e. (163);
--   (b) this equals the classical $\beta_\epsilon\big((\mu',1-\mu')^{\otimes n}\,\|\,(\lambda,1-\lambda)^{\otimes n}\big)$ with $\mu'=(1-p)+p/d^2$, $\lambda=1/d^2$, i.e. (164).
--
--   Differences from the source:
--   - encoding: sup_ρ I^ALL_ϵ(D^{⊗n}, ρ) = D^ALL_ϵ(…) (163) and D^ALL_ϵ(…) = D_ϵ(…) (164) → the equivalent statement about β = 2^{−D} (resp. β = 2^{−I}); reason: −log is strictly decreasing on (0,1] and −log 0 = +∞; the β form is equivalent and avoids the junk value Real.logb 2 0 = 0
--   - encoding: φ(p)^{⊗n} on (ÃB)^n → tensorPowOp (isotropic d p) n on Ã^n B^n (the fixed reordering (x, y) ↦ (x_i, y_i)_i); reason: the systems are reordered as the notation φ(p)^{⊗n}_{Ã^nB^n} prescribes
--   - reading: D^ALL_ϵ((µ, 1 − µ)^{⊗n}, (λ, 1 − λ)^{⊗n}) in (164), µ overloaded → the classical β_ϵ of Definition 1 for the laws (µ′, 1 − µ′)^{⊗n}, (λ, 1 − λ)^{⊗n} on {0,1}^n; reason: the arguments are probability distributions (commuting states, p. 3); the paper’s µ = (1 − p) + p/d² is renamed µ′ to avoid the clash with the maximally mixed state µ_Q
--   - reading: d-dimensional depolarising channel with parameter p; n uses → d ≥ 1, p ∈ [0,1], n ≥ 1; reason: the paper’s ranges (p the failure probability, 0.15 in Fig. 4)
--   - reading: ϵ an error probability → ϵ ∈ [0,1] as a hypothesis; reason: the paper’s range of ϵ (Theorem 22’s proof: ϵ_j ∈ [0,1]); outside it Definitions 1-3 are degenerate
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Depolarising channel, Eqs. (163)-(164) (Section VI), p. 12

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting
import Definitions.hex_2e.hex_99.Def_FBConverseQC_Examples

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Section VI, Eqs. (163)-(164), p. 12: for the `d`-dimensional depolarising
channel `D` with parameter `p`, `sup_{ρ_{A^n}} I^ALL_ϵ(D^{⊗n}, ρ_{A^n}) = D^ALL_ϵ(φ(p)^{⊗n} ‖ µ_{Ã^n} µ_{B^n})`
with `φ(p) = D[Φ_{ÃA}/d]` and `µ = 1/d` (`φ(p)^{⊗n}` reordered to `Ã^n B^n`), and this equals the
classical `D_ϵ((µ′, 1 − µ′)^{⊗n} ‖ (λ, 1 − λ)^{⊗n})`, `µ′ = (1 − p) + p/d²`, `λ = 1/d²`; stated at the
`β` level. -/
theorem depolarising_eq_163_164 (d : ℕ) (hd : 1 ≤ d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) (ϵ : ℝ) (hϵ0 : 0 ≤ ϵ) (hϵ1 : ϵ ≤ 1) :
    (⨅ ρ : {ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ // IsState ρ},
        betaChanALL ϵ (tensorPow (depol d p) n) ρ.1) =
      betaALL ϵ (tensorPowOp (isotropic d p) n) ((((1 : ℝ) / (d : ℝ) ^ (2 * n) : ℝ) : ℂ) • 1) ∧
    betaALL ϵ (tensorPowOp (isotropic d p) n) ((((1 : ℝ) / (d : ℝ) ^ (2 * n) : ℝ) : ℂ) • 1) =
      betaClassical ϵ (bernProd n ((1 - p) + p / (d : ℝ) ^ 2)) (bernProd n (1 / (d : ℝ) ^ 2)) := by sorry

end FBConverseQC
