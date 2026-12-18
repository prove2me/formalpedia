-- Prove2me | Theorems.hex_90.hex_f8.Thm_DepolGaussian_lemma_IV_5
-- name    : DepolGaussian.lemma_IV_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:51:08.097072+00:00
-- url     : https://prove2.me/theorems/90f81978-764e-5feb-8f19-2152824c0ace
-- title:
--   Lemma IV.5: the typical thermal attenuators are $\varepsilon^{\mathrm{att}}_{M,K}$-close to $\mathcal G_\eta$ on pure states within the cutoff, $\varepsilon^{\mathrm{att}}_{M,K}\to0$
-- statement:
--   Fix $0<\eta\le1$ and a cutoff $K$. There are $\varepsilon^{\mathrm{att}}_{M,K}\to0$ ($M\to\infty$) such that for all $N\le M$ with $N/M\in[\eta-\delta,\eta+\delta]$, $\delta=\sqrt{2\log M/M}$, and every bipartite pure state $|\psi\rangle_{RA}$ whose marginal $\rho=\operatorname{Tr}_R|\psi\rangle\langle\psi|$ is supported within the first $K$ excitations,
--   $$\Big\|\mathrm{id}_R\otimes\mathcal A_{\frac{1+\eta}{2\eta}}\circ\mathcal L_{\frac{2\eta}{1+\eta}\frac NM}(\psi)-\mathrm{id}_R\otimes\mathcal A_{\frac{1+\eta}{2\eta}}\circ\mathcal L_{\frac{2\eta^2}{1+\eta}}(\psi)\Big\|_1\le\varepsilon^{\mathrm{att}}_{M,K}.$$
--
--   Differences from the source:
--   - reading: η not restricted in the statement (standing η ∈ [0,1], p. 9) → 0 < η ≤ 1; reason: G = (1+η)/(2η) is undefined at η = 0; every object of the statement is defined for η ∈ (0,1] (at η = 1, G = 1 and T = 1, so both channels are the identity and the claim holds), and the standing range is η ∈ [0,1] (p. 9), so only η = 0 is excluded
--   - reading: window √(2 log M / M) with log unspecified → √(2 · log₂ M / M) (Real.logb 2); reason: the paper's convention 'all logarithms are taken to base 2' (p. 9); the base-2 window is wider than the natural-log one, so the statement implies the natural-log version
--   - reading: N/M in the typical window (N a sector index) → N ≤ M; reason: N labels a spin sector of M qubits (p. 23); for N > M the loss parameter 2ηN/((1+η)M) can exceed 1
--   - encoding: bipartite pure state |ψ⟩_RA with marginal supported within the first K excitations → unit vector ψ ∈ C^r ⊗ F_K for every r; reason: such a ψ lies in R' ⊗ F_K for a subspace R' of R of dimension ≤ K+1 (Schmidt decomposition)
--   - encoding: trace norm on R ⊗ ℓ²(ℕ) → traceNorm: sup of trace norms of finite compressions, in [0,∞], unhalved; reason: equals the trace norm of a trace-class operator
-- source:
--   arXiv:2609.39747v3, Lemma IV.5, p. 23

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits
import Definitions.hex_a8.hex_4c.Def_DepolGaussian_Bosonic

set_option autoImplicit false

open Filter Topology

namespace DepolGaussian

/-- Lemma IV.5 (arXiv:2609.39747v3, p. 23). Fix `η ∈ (0,1]` and a cutoff `K`. There are
`ε^att_{M,K} → 0` (`M → ∞`) such that for all `N ≤ M` with
`N/M ∈ [η − δ, η + δ]`, `δ = √(2 log₂ M / M)`, every finite reference system `ℂ^r` and every
pure state `|ψ⟩_{RA}` whose marginal `ρ = Tr_R |ψ⟩⟨ψ|` is supported in `F_K`,
`‖(id_R ⊗ A_{(1+η)/(2η)} ∘ L_{(2η/(1+η))(N/M)})(ψ) − (id_R ⊗ A_{(1+η)/(2η)} ∘ L_{2η²/(1+η)})(ψ)‖₁
  ≤ ε^att_{M,K}` (trace norm on `ℂ^r ⊗ ℓ²(ℕ)`, unhalved). -/
theorem lemma_IV_5 (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (K : ℕ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ M N : ℕ, N ≤ M → |(N : ℝ) / M - η| ≤ Real.sqrt (2 * Real.logb 2 M / M) →
        ∀ (r : ℕ) (ψ : Fin r × Fin (K + 1) → ℂ), IsUnitVec ψ →
          traceNorm (ampliate (cutFock K (attOf η ((N : ℝ) / M))) (pureState ψ) -
              ampliate (cutFock K (thermalAtt η)) (pureState ψ)) ≤
            ENNReal.ofReal (ε M) := by sorry

end DepolGaussian
