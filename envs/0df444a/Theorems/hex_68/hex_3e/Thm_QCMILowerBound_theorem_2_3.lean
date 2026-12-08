-- Prove2me | Theorems.hex_68.hex_3e.Thm_QCMILowerBound_theorem_2_3
-- name    : QCMILowerBound.theorem_2_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:39.802385+00:00
-- url     : https://prove2.me/theorems/683e822a-240b-5eea-a860-9137fd6963f0
-- title:
--   Theorem 2.3 — $S(\rho\|\sigma)-S(\Phi(\rho)\|\Phi(\sigma))\ge-2\log\operatorname{Tr}\big(\sqrt\rho\sqrt{\exp[\log\sigma+\Phi^*(\log\Phi(\rho))-\Phi^*(\log\Phi(\sigma))]}\big)$
-- statement:
--   Let $\rho,\sigma$ be density matrices on a finite-dimensional $\mathcal H$ and $\Phi$ a quantum channel (linear, completely positive, trace preserving) from operators on $\mathcal H$ to operators on a finite-dimensional $\mathcal K$, with Hilbert–Schmidt dual $\Phi^*$ ($\operatorname{Tr}(\Phi^*(X)Y)=\operatorname{Tr}(X\Phi(Y))$). If $\sigma$, $\Phi(\sigma)$ and $\Phi(\rho)$ are positive definite, then
--   $$S(\rho\|\sigma)-S(\Phi(\rho)\|\Phi(\sigma))\ \ge\ -2\log\operatorname{Tr}\Big(\sqrt\rho\sqrt{\exp[\log\sigma+\Phi^*(\log\Phi(\rho))-\Phi^*(\log\Phi(\sigma))]}\Big),$$
--   where $S(\rho\|\sigma)=\operatorname{Tr}\rho(\log\rho-\log\sigma)$ (natural logarithm; both relative entropies are finite here) and the trace on the right is a positive real number.
--
--   Differences from the source:
--   - encoding: finite-dimensional complex Hilbert spaces (p. 1) → finite index types ι, κ : Type; operators are complex matrices; reason: every finite-dimensional space is ℂ^d for a finite type
--   - reading: log, base not fixed by the paper → natural logarithm (Real.log; matrix log by functional calculus; entropies in nats); reason: the proofs pair log with exp (exp(−½ I(A:C|B)) = exp Tr(e^H K), p. 4), so the constants are nats constants
--   - reading: 'two density matrices ρ, σ', with log σ, log Φ(ρ), log Φ(σ) printed (undefined for singular matrices) → hypotheses: σ, Φ(σ) and Φ(ρ) positive definite; ρ arbitrary; reason: the widest domain on which every printed logarithm is defined; log ρ enters only through Tr ρ log ρ inside S(ρ‖σ), where 0 log 0 = 0 is the paper's own convention
--   - generalization: 'a quantum channel Φ over H' (output space H) → Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ with output space κ possibly different from ι; reason: specializes to κ = ι; the proof never uses that input and output spaces agree
--   - encoding: S(ρ‖σ) with value +∞ when supp ρ ⊄ supp σ → published EReal-valued relEntropy; the difference is taken in EReal and the right side is a real number cast to EReal; reason: σ and Φ(σ) are positive definite, so both relative entropies are finite reals and EReal subtraction is real subtraction
--   - encoding: Φ* 'a dual of Φ with respect to Hilbert-Schmidt inner product' → hsDual Φ, entries Φ*(X)_ij = Tr(X Φ(|j⟩⟨i|)), the unique map with Tr(Φ*(X) Y) = Tr(X Φ(Y)); reason: for a Hermiticity-preserving Φ (every channel) this equals the adjoint for ⟨A, B⟩ = Tr(A†B)
--   - encoding: Tr(√X √Y) for positive semidefinite X and positive definite Y (a positive real number) → real part of the complex trace; reason: the trace is real (and positive) on the stated domain, so taking the real part changes no instance
-- source:
--   L. Zhang, J. Wu, A lower bound of quantum conditional mutual information, arXiv:1403.1424v2, Theorem 2.3, p. 6

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_15.hex_c5.Def_MomentPolytopes_QuantumFunctionals_RelativeEntropy
import Definitions.hex_93.hex_bf.Def_QCMILowerBound_MatrixFunctions
import Definitions.hex_f8.hex_d5.Def_QCMILowerBound_hsDual

open scoped Matrix ComplexOrder

namespace QCMILowerBound

/-- L. Zhang, J. Wu, arXiv:1403.1424v2, Theorem 2.3 (p. 6). For density matrices `ρ`, `σ` on a
finite-dimensional `H` (index type `ι`) and a quantum channel `Φ` (linear, completely positive,
trace preserving; published `IsCPTP`) from `H` to a finite-dimensional `K` (index type `κ`), with
`Φ*` its Hilbert-Schmidt dual (`Tr(Φ*(X) Y) = Tr(X Φ(Y))`): if `σ`, `Φ(σ)` and `Φ(ρ)` are positive
definite, then
`S(ρ‖σ) − S(Φ(ρ)‖Φ(σ)) ≥ −2 log Tr(√ρ √exp[log σ + Φ*(log Φ(ρ)) − Φ*(log Φ(σ))])`.
`S(·‖·)` is the published relative entropy (natural logarithm, `+∞` off the support condition;
both values are finite here), the logarithm on the right is natural and the trace is real and
positive (its real part is taken). -/
theorem theorem_2_3 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ σ : Matrix ι ι ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hσ : QAlgorithms.IsDensityMatrix σ)
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (hΦ : MomentPolytopes.QuantumFunctionals.IsCPTP Φ)
    (hσpd : σ.PosDef) (hΦσ : (Φ σ).PosDef) (hΦρ : (Φ ρ).PosDef) :
    MomentPolytopes.QuantumFunctionals.relEntropy ρ σ -
        MomentPolytopes.QuantumFunctionals.relEntropy (Φ ρ) (Φ σ) ≥
      ((-2 * Real.log (msqrt ρ * msqrt (mexp (mlog σ + hsDual Φ (mlog (Φ ρ)) -
        hsDual Φ (mlog (Φ σ))))).trace.re : ℝ) : EReal) := by sorry

end QCMILowerBound
