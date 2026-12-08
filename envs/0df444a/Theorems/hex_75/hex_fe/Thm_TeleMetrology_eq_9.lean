-- Prove2me | Theorems.hex_75.hex_fe.Thm_TeleMetrology_eq_9
-- name    : TeleMetrology.eq_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:45.357483+00:00
-- url     : https://prove2.me/theorems/75fee059-4f29-5afa-b549-6349778c217d
-- title:
--   Eq. (9): $\mathrm{Var}(\bar n_T)\ge\bar n_T(\bar n_T+1)/n$ for thermal-loss and amplifier channels, Eqs. (77)-(78) (corrected: amplitudes $\sqrt\eta$, $\sqrt{|1-\eta|}$; QCRB regularity)
-- statement:
--   Let $\eta\ge0$, $\eta\ne1$, and let $\mathcal E_{\bar n}$ be the single-mode thermal-loss channel ($0\le\eta<1$) or amplifier ($\eta>1$) with gain $\eta$ and thermal noise $\bar n$ (covariance matrix $V\mapsto\eta V+|1-\eta|(\bar n+\tfrac12)I$, first moments scaled by $\sqrt\eta$), for every $\bar n>0$. Let $\bar n>0$ and $n\ge1$; the parameter set is $(0,\infty)$.
--   (a) (Eq. (77)) For every $\mu>1/2$ the QFI of $\bar n'\mapsto\rho^\mu_{\mathcal E_{\bar n'}}$ at $\bar n$ is
--   $$B(\bar n,\mu)=\frac1{\bar n(\bar n+1)}\cdot\frac{|1-\eta|(2+4\bar n)\mu+1-\eta}{|1-\eta|(2+4\bar n)\mu+1+\eta}.$$
--   (b) (Eq. (78)) The adaptive QFI over energy-bounded protocols is $\bar I^n_{\bar n}=n/[\bar n(\bar n+1)]$; the limits $G(\bar n')=\lim_\mu F(\rho^\mu_{\mathcal E_{\bar n}},\rho^\mu_{\mathcal E_{\bar n'}})$ exist and $\limsup_{\bar n'\to\bar n}8[1-G(\bar n')]/(\bar n'-\bar n)^2=1/[\bar n(\bar n+1)]$.
--   (c) (Eq. (9)) For every valid energy-bounded adaptive protocol and every real-valued measurement of its output giving an estimate of $\bar n$ that is locally unbiased at $\bar n$ with second moment continuous at $\bar n$: $\mathrm{Var}(\bar n)\ge\bar n(\bar n+1)/n$.
--   (d) Achievability: the QFI of $\bar n'\mapsto\rho^{\mu\,\otimes n}_{\mathcal E_{\bar n'}}$ (non-adaptive TMSV protocol) at $\bar n$ tends to $n/[\bar n(\bar n+1)]$ as $\mu\to\infty$.
--
--   Differences from the source:
--   - correction: the channel transforms x̂ → ηx̂ + |1 − η|x̂_T + ξ (main text, p. 3) → amplitudes √η and √|1 − η|: covariance matrix V ↦ ηV + |1 − η|(n̄ + 1/2)I, first moments ×√η (IsThermalLossOrAmp); reason: notation slip: the Supplement's Eq. (74) (V → ηV + |1 − η|(n̄_T + 1/2)) and Eq. (75) (entries √(η(µ² − 1/4))) fix the amplitudes; no case is excluded
--   - encoding: Gaussian channels defined by their action on quadratures / moments → Kraus operators whose action on characteristic functions χ_ρ(α) = Tr(ρD(α)) is χ_ρ(√η α)·e^{−|1−η|(n̄+1/2)|α|²}; reason: a characteristic function determines the operator, so this fixes the channel; vacuum covariance I/2 as in (74)
--   - reading: 8[1 − F(ρ_θ, ρ_{θ+dθ})]/dθ² with infinitesimal dθ (Eqs. (1), (7)) → limsup of 8(1 − F(ρ_θ, ρ_θ'))/(θ' − θ)² as θ' → θ inside Θ \ {θ}, valued in [0, ∞] (qfiOf); reason: the paper's expression whenever the limit exists; the limsup needs no differentiability and makes the identities exact
--   - encoding: Var(θ) ≥ 1/Ī^n_θ for the estimate obtained by measuring the output (p. 2) → a real-valued measurement is an affine map from states to Borel probability measures on ℝ (a POVM on ℝ); the bound is written (Ī^n_θ)⁻¹ ≤ Var in [0, ∞] with 1/∞ = 0; θ must be an accumulation point of Θ; reason: Lean convention; at an isolated point of Θ no derivative of the mean is defined, and with Ī = ∞ the product form Ī·Var ≥ 1 would fail at Var = 0
--   - correction: QCRB quoted from [1, 2] for an unbiased estimator, without regularity conditions → the estimator is locally unbiased at θ (finite second moments near θ, mean θ at θ, derivative of the mean 1) and its second moment is continuous at θ; reason: standard regularity of the Cramér-Rao bound (the paper quotes the QCRB [1, 2] and notes discontinuities of fidelity and QFI at border points, PDF 19); the continuity premise controls the variance at θ + dθ in the fidelity form of the bound. Excluded cases: estimators whose second moment jumps at θ
--   - generalization: bosonic adaptive protocols with registers bounded in energy by N(n) for any θ and µ (PDF 8), and Ī^n_θ including the energy-unbounded asymptotic protocols (PDF 11) → BProtocol with registers made of a finite-dimensional system and finitely many modes, channels given by Kraus operators; EnergyBounded bounds, for each parameter value t, the mean photon number of every state fed into a probing by a finite N(t); Ī^n_θ = sup over valid energy-bounded protocols (each TMSV protocol of a finite-energy family is one); reason: the paper's class is contained in this one, so the variance bounds for every energy-bounded protocol generalize the paper's; the proof, Eqs. (27)-(33), (44), compares states only at the parameter values involved; a bound uniform over an unbounded parameter set would exclude the TMSV protocols themselves (for w ∈ (0, ∞) the register energy after one probing grows with w), whose limit performance the paper includes in Ī^n_θ; with the per-parameter bound they belong to the class and the supremum is the paper's
--   - reading: Eq. (9) 'is achievable for large n'; Ī^n = n lim_µ B(n̄_T, µ) (78) → (d): the QFI of the n-fold TMSV Choi-approximating family tends to n/[n̄(n̄+1)] as µ → ∞; (b) states both the adaptive QFI and the asymptotic Choi QFI of the display order; reason: the paper's asymptotic protocol P̃ = lim_µ P̃_µ (Eq. (53)); attainment of the QCRB by the measurement is the general clause of Theorem 2
-- source:
--   S. Pirandola and C. Lupo, Ultimate Precision of Adaptive Noise Estimation, arXiv:1609.02160v3, Eq. (9), p. 3

import Mathlib
import Definitions.hex_73.hex_7e.Def_TeleMetrology_Gaussian

open Filter Topology MeasureTheory
open scoped ENNReal

namespace TeleMetrology

/-- **Eq. (9)**, p. 3 (arXiv:1609.02160v3), with Eqs. (74)–(78), pp. 13–14: ultimate adaptive
precision for thermal noise. Let `E n̄` be the single-mode thermal-loss channel (`0 ≤ η < 1`) or
amplifier (`η > 1`) with gain `η` and thermal noise `n̄` (CM action `V ↦ ηV + |1−η|(n̄ + 1/2)I`,
amplitudes `√η`), for every `n̄ > 0`. For every `n̄ > 0` and `n ≥ 1`:
(a) (Eq. (77)) for every TMSV energy `µ > 1/2`, the QFI of `n̄' ↦ ρ^µ_{E_{n̄'}}` at `n̄` is
`[1/(n̄(n̄+1))] · [|1−η|(2+4n̄)µ + 1 − η]/[|1−η|(2+4n̄)µ + 1 + η]`;
(b) (Eq. (78)) the adaptive QFI over energy-bounded protocols is `n/[n̄(n̄+1)]`, and the
asymptotic Choi QFI `8[1 − lim_µ F(ρ^µ_{E_{n̄}}, ρ^µ_{E_{n̄'}})]/(n̄' − n̄)²` (the µ-limits exist)
has limsup `1/[n̄(n̄+1)]`;
(c) (Eq. (9)) every locally unbiased estimate of `n̄` from any valid energy-bounded adaptive
protocol (second moment continuous at `n̄`) has `Var(n̄) ≥ n̄(n̄+1)/n`;
(d) achievability: the QFI of `ρ^{µ ⊗ n}_{E_{n̄}}` (non-adaptive TMSV protocol) tends to
`n/[n̄(n̄+1)]` as `µ → ∞`. -/
theorem eq_9 (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≠ 1) (E : ℝ → ℕ → Matrix (Fock 1) (Fock 1) ℂ)
    (hE : ∀ t > 0, IsThermalLossOrAmp (E t) η t) (nbar : ℝ) (hnbar : 0 < nbar) (n : ℕ)
    (hn : 1 ≤ n) :
    (∀ mu : ℝ, 1 / 2 < mu →
      bqfi (Set.Ioi 0) (fun t => choiMu mu (E t)) nbar =
        ENNReal.ofReal (1 / (nbar * (nbar + 1)) *
          ((|1 - η| * (2 + 4 * nbar) * mu + 1 - η) / (|1 - η| * (2 + 4 * nbar) * mu + 1 + η)))) ∧
    bAdaptiveQFI (Set.Ioi 0) E n nbar = ENNReal.ofReal (n / (nbar * (nbar + 1))) ∧
    (∃ G : ℝ → ℝ,
      (∀ t > 0, Tendsto (fun mu => fidOp (choiMu mu (E nbar)) (choiMu mu (E t))) atTop (𝓝 (G t))) ∧
      qfiOf (Set.Ioi 0) nbar G = ENNReal.ofReal (1 / (nbar * (nbar + 1)))) ∧
    (∀ P : BProtocol 1 1 n, P.IsValid → P.EnergyBounded (fun t : Set.Ioi (0 : ℝ) => E t) →
      ∀ law : Matrix (Reg P.kOut P.MOut) (Reg P.kOut P.MOut) ℂ → Measure ℝ,
        IsRealMeasurementOn IsDensityOp law →
        IsLocallyUnbiased (Set.Ioi 0) law (fun t => P.output (E t)) nbar →
        SecondMomentContinuous (Set.Ioi 0) law (fun t => P.output (E t)) nbar →
        nbar * (nbar + 1) / n ≤ estVar law (fun t => P.output (E t)) nbar) ∧
    Tendsto (fun mu => bqfi (Set.Ioi 0) (fun t => tensorPow (choiMu mu (E t)) n) nbar) atTop
      (𝓝 (ENNReal.ofReal (n / (nbar * (nbar + 1))))) := by sorry

end TeleMetrology
