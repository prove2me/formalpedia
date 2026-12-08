-- Prove2me | Theorems.hex_d6.hex_b0.Thm_AmortChanDiv_lemma_12
-- name    : AmortChanDiv.lemma_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:43.161716+00:00
-- url     : https://prove2.me/theorems/d6b0fd8b-e33e-5d80-bc2a-121fc9cda88c
-- title:
--   Lemma 12 — $D_{\max}(N\|M)$ is the max-relative entropy of the Choi states, an SDP
-- statement:
--   For quantum channels $N,M:A\to B$: $D_{\max}(N\|M)=D_{\max}(N(\Phi_{RA})\|M(\Phi_{RA}))$ (91) with $\Phi_{RA}$ maximally entangled, $R\cong A$; and $D_{\max}(N\|M)=\log\inf\{\lambda:N(\Gamma_{RA})\le\lambda M(\Gamma_{RA})\}$ (103), $\Gamma_{RA}=|A|\Phi_{RA}$.
--
--   Differences from the source:
--   - reading: "which is an SDP" → the representation (103) as a second equality; reason: (103) is how the proof (p. 19) establishes the SDP clause
--   - encoding: log inf{λ : N(Γ) ≤ λ M(Γ)} → ⨅ over real l with l·M(Γ) − N(Γ) PSD of log2E l (log₂ inf ∅ = +∞); reason: log₂ is monotone; the infimum is attained
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Lemma 12, p. 18

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Lemma 12** (p. 18). `D_max(N‖M) = D_max(N(Φ_RA)‖M(Φ_RA))` (91) with `Φ_RA` maximally
entangled (`R ≅ A`), and the SDP form (103): `D_max(N‖M) = log₂ inf{λ : N(Γ_RA) ≤ λ M(Γ_RA)}`
with `Γ_RA = |A| Φ_RA` (`log₂ inf ∅ = +∞`). -/
theorem lemma_12 [Nonempty a] (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) :
    chanD dmaxF N M = dmax (idTensor a N (maxEnt a)) (idTensor a M (maxEnt a)) ∧
    chanD dmaxF N M =
      ⨅ (l : ℝ) (_ : (l • idTensor a M (unnormMaxEnt a) - idTensor a N (unnormMaxEnt a)).PosSemidef),
        log2E l := by sorry

end AmortChanDiv
