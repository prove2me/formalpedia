-- Prove2me | Theorems.hex_4b.hex_e2.Thm_DeFinettiAnyDist_corollary_3
-- name    : DeFinettiAnyDist.corollary_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:22.446028+00:00
-- url     : https://prove2.me/theorems/4be2dada-6034-568b-96b2-fa824696101d
-- title:
--   Corollary 3 — diamond-norm standard de Finetti for channels
-- statement:
--   **Corollary 3 (Diamond-norm standard de Finetti).** Under the assumptions of Theorem 2 ($0\le k\le n$, $d_A,d_B\ge1$, $\mathcal N^{(n)}\in\mathrm{CPTP}(A^n,B^n)$ permutation-covariant (60), no no-signalling condition, reduced channel (59)), there is a probability measure $\nu_{nk}$ on $\mathrm{CPTP}(A,B)$ with
--   $$\Big\|\operatorname{Tr}_{n-k}\mathcal N^{(n)}-\int\Phi^{\otimes k}d\nu_{nk}(\Phi)\Big\|_\diamond\le\frac{2d_A^2d_B^2k}n+4d_Ak\sqrt{\frac{d_A^2d_B^2-1}{n+d_A^2d_B^2-1}}+\frac{2d_A^2k^2}{n+d_A^2d_B^2-1}.\qquad(92)$$
--   The diamond norm is the completely bounded trace norm, without a factor $\tfrac12$.
--
--   Differences from the source:
--   - encoding: CPTP(A, B), measure on CPTP(A, B), ∫ Φ^{⊗k} dν(Φ) → the published `MatrixMap` with `IsCompletelyPositive ∧ IsTracePreserving`; the Borel structure induced by the Choi matrix; `mixMap` defined on matrix units with `MapIntegrable`; reason: a linear map is determined by its values on matrix units, and the Choi map is a linear bijection, so this is the Borel structure of the finite-dimensional topology and the Bochner integral of the maps
--   - encoding: ‖Λ‖_⋄ ≤ c → `DiamondLE Λ c`: ‖(Λ ⊗ id_{A^k})(ρ)‖_1 ≤ c for every state ρ on A^k ⊗ A^k; reason: for Hermiticity-preserving Λ (a difference of CP maps) the diamond norm is the supremum of ‖(Λ⊗id)(ρ)‖_1 over states with a reference of the input dimension; no factor ½ (the paper uses that the distance of two channels is at most 2)
--   - encoding: Tr_{n−k} traces out n − k of the n systems → `ptraceLast` traces out the last n − k sites; reason: the paper fixes positions k+1, …, n in (58)-(59); under permutation invariance the choice does not matter
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Corollary 3, p. 25

import Mathlib
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_d6.hex_7f.Def_DeFinettiAnyDist_Channels
import Definitions.hex_c7.hex_b0.Def_DeFinettiAnyDist_ChannelSetting

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace DeFinettiAnyDist

/-- **Corollary 3** (Diamond-norm standard de Finetti; arXiv:2609.40343v1, Corollary 3, p. 25).
Under the assumptions of Theorem 2 (`0 ≤ k ≤ n`, `𝒩^{(n)} ∈ CPTP(A^n, B^n)` permutation-covariant,
`𝒩^{(k)}` the reduced channel (59)), there is a probability measure `ν_{nk}` on `CPTP(A, B)` with
`‖Tr_{n-k} 𝒩^{(n)} - ∫ Φ^{⊗k} dν_{nk}(Φ)‖_⋄ ≤ 2d_A²d_B²k/n + 4d_A k √((d_A²d_B² - 1)/(n + d_A²d_B² - 1))
  + 2d_A²k²/(n + d_A²d_B² - 1)` (92), the diamond norm without a factor `1/2`. -/
theorem corollary_3 (dA dB n k : ℕ) (hdA : 1 ≤ dA) (hdB : 1 ≤ dB) (hkn : k ≤ n)
    (N : MatrixMap (Fin n → Fin dA) (Fin n → Fin dB) ℂ) (hN : IsChannel N)
    (hcov : IsPermCovariant N) :
    ∃ ν : Measure (Channel (Fin dA) (Fin dB)),
      IsProbabilityMeasure ν ∧ MapIntegrable ν (fun Φ => chanPow k Φ.1) ∧
      DiamondLE (reducedChannel hkn N - mixMap ν (fun Φ => chanPow k Φ.1))
        (2 * stdChanBound dA dB n k) := by sorry

end DeFinettiAnyDist
