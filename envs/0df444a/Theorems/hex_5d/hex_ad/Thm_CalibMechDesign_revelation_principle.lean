-- Prove2me | Theorems.hex_5d.hex_ad.Thm_CalibMechDesign_revelation_principle
-- name    : CalibMechDesign.revelation_principle
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:05:53.562901+00:00
-- url     : https://prove2.me/theorems/5dad4136-131b-5cd0-84a9-48fd53063d84
-- title:
--   Revelation principle for calibrated mechanism design (Appendix D.1)
-- statement:
--   Fix participation and reporting strategies $(p_i,\sigma_i)_{i\in[N]}$, a mechanism $(\varphi,M)$ with message spaces $M_i$ (standard Borel), and an information structure $(\pi,\hat S)$ calibrated with the mechanism and the strategies, such that $(p_i,\sigma_i)_i$ is an equilibrium. Then there is a direct mechanism $\varphi^*:\Theta\times\Omega\times[0,1]\to\Delta(A)$ whose calibrated information structure $(\pi^*,S^*)$ (calibrated under truthtelling and full participation) makes truthtelling and full participation an equilibrium, i.e. $\varphi^*\in M_{\rm cal}$, and $\varphi^*$ implements the same outcome distribution over $A\times\Theta\times\Omega$ as $(\varphi,(p_i,\sigma_i)_i,\pi)$. The information structure need not have finite support.
--
--   Differences from the source:
--   - reading: we construct a direct mechanism (φ*,Θ) and a calibrated information structure (π*,S*) ... such that truthtelling and full participation is an equilibrium → ∃ φ* with φ* ∈ M_cal (IC(θi,s*i) and IR(θi,s*i) under π_φ*) and calibOutcomeN φ* = the outcome distribution of the original mechanism under the strategies; reason: truthtelling and full participation being an equilibrium of the direct mechanism with its calibrated structure is exactly Definition 2; the equality of outcome distributions is the 'without loss of generality' claim on PDF 8
--   - reading: equilibrium: σ_i and p_i optimal for all θ_i, ŝ_i ∈ Ŝ_i and ε_i given the posterior µ_i(θ_i,ŝ_i) → integrated Bayes–Nash form: for every agent, type and measurable deviation (ŝ_i,ε_i) ↦ (p',m'), the strategy's expected payoff under µ0(ω) f_i(θ_i|ω) dε0 dε_i is at least the deviation's; reason: posteriors are defined only almost everywhere (and not at all off the signal's support); for a finite-support structure this is optimality at every signal in the support
--   - encoding: φ_J : M_J × Ω × [0,1] → Δ(A_J) for nonempty J → φ J : (∀ i, M_i) → Ω → [0,1] → Δ(A) depending only on m_J and giving a∅_i to every i ∉ J; reason: the extension φ_J(m_J,ω,ε0)(a_J) × δ_{a∅,-J} used on PDF 62; same mechanisms
--   - reading: calibrated IC(θi,s*i)/IR(θi,s*i) for every signal on the support → for almost every signal, through posterior maps; reason: conditional expectations given a continuous signal are defined only almost everywhere; for a calibrated structure with finite support this is every signal in the support
--   - encoding: message spaces M_i Polish with their Borel σ-algebra; φ_J, (p_i,σ_i) and π transition maps between these spaces → M_i standard Borel; hypotheses hφ (φ_J jointly measurable in (m,ε0)), hst ((p_i,σ_i) measurable in (ŝ_i,ε_i)) and hπ (π(ω,·) measurable in ε0); reason: the appendix's convention that all sets are Polish with Borel σ-algebras and all maps are measurable (PDF 38); every expectation in the calibration and equilibrium conditions needs it; no instance of the source is excluded
--   - encoding: Δ(Ω), Δ(A), ε ~ U[0,1] → points of stdSimplex (finite sets) with the subspace Borel σ-algebra; ε ∈ unitInterval with Lebesgue measure volume; reason: Lean convention; same objects
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Revelation principle (unnumbered, Appendix D.1), p. 61 (PDF 62)

import Mathlib
import Definitions.hex_7b.hex_9a.Def_CalibMechDesign_Indirect

namespace CalibMechDesign

/-- **Revelation principle for calibrated mechanism design** (Doval and Smolin, Calibrated
Mechanism Design, arXiv:2512.17858v2, Revelation principle (unnumbered, Appendix D.1, PDF 62),
p. 61 (PDF 62)). Fix strategies `(p_i, σ_i)_i`, a mechanism `(φ, M)` and an information structure
`(π, Ŝ)` calibrated with the mechanism such that `(p_i, σ_i)_i` is an equilibrium. Then there is a
direct mechanism `(φ*, Θ)` whose calibrated information structure `(π*, S*)` (calibrated under
truthtelling and full participation) makes truthtelling and full participation an equilibrium,
i.e. `φ* ∈ M_cal`; moreover `φ*` implements the same outcome distribution on `A × Θ × Ω`.

**Formalization Note.**
* General message spaces (standard Borel, the appendix's Polish convention) and general
  (not finitely supported) information structures; the paper's proof treats the finite-support
  case, the claim (PDF 8) is general.
* `φ*` with its calibrated information structure `π_{φ*}` is IC and IR in the sense of
  Definition 2 (`CalibICIRN`), which is "truthtelling and full participation is an equilibrium"
  of the direct mechanism.
* The equality of outcome distributions is the "without loss of generality" reading of the
  claim (PDF 8). Equilibrium is the integrated (Bayes–Nash) form, i.e. optimality for almost
  every signal. -/
theorem revelation_principle {ι Ω : Type*} {Θ A Msg : ι → Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Ω] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, MeasurableSpace (Msg i)] [∀ i, StandardBorelSpace (Msg i)]
    (M : MAModel ι Ω Θ A) (φ : Finset ι → (∀ i, Msg i) → Ω → unitInterval → (∀ i, A i) → ℝ)
    (st : IndStrategies ι Θ A Msg) (π : Ω → unitInterval → ∀ i, Msg i → A i → ℝ)
    (hφ : IsIndirectMech M.a0 φ) (hst : st.IsMeasurable) (hπ : ∀ ω, Measurable (π ω))
    (hcal : IsCalibratedWith M φ st π) (heq : IsIndEquilibrium M st π) :
    ∃ φstar : (∀ i, Θ i) → Ω → unitInterval → (∀ i, A i) → ℝ,
      IsMechanismN φstar ∧ CalibICIRN M φstar ∧
        calibOutcomeN M φstar = indirectOutcome M φ st π := by sorry

end CalibMechDesign
