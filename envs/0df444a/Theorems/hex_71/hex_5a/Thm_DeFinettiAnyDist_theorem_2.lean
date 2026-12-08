-- Prove2me | Theorems.hex_71.hex_5a.Thm_DeFinettiAnyDist_theorem_2
-- name    : DeFinettiAnyDist.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:16.924968+00:00
-- url     : https://prove2.me/theorems/715a1e74-8878-5ff7-821d-36fb60f01293
-- title:
--   Theorem 2 — standard de Finetti representation for channels in CP order
-- statement:
--   **Theorem 2 (Standard de Finetti representation for channels).** Fix $0\le k\le n$, $\dim A=d_A\ge1$, $\dim B=d_B\ge1$, and let $\mathcal N^{(n)}\in\mathrm{CPTP}(A^n,B^n)$ be permutation-covariant (60). No no-signalling condition is assumed. Let $\operatorname{Tr}_{n-k}\mathcal N^{(n)}=\mathcal N^{(k)}\in\mathrm{CPTP}(A^k,B^k)$ be the reduced channel defined by (59). Then there exists a probability measure $\nu_{nk}$ on $\mathrm{CPTP}(A,B)$ such that
--   $$(1-\varepsilon_{nk})\operatorname{Tr}_{n-k}\mathcal N^{(n)}\le_{\mathrm{CP}}\int\Phi^{\otimes k}\,d\nu_{nk}(\Phi)\qquad(7)$$
--   for some $\varepsilon_{nk}$ with
--   $$\varepsilon_{nk}\le\frac{d_A^2d_B^2k}n+2d_Ak\sqrt{\frac{d_A^2d_B^2-1}{n+d_A^2d_B^2-1}}+\frac{d_A^2k^2}{n+d_A^2d_B^2-1}.\qquad(8)$$
--
--   Differences from the source:
--   - encoding: CPTP(A, B), measure on CPTP(A, B), ∫ Φ^{⊗k} dν(Φ) → the published `MatrixMap` with `IsCompletelyPositive ∧ IsTracePreserving`; the Borel structure induced by the Choi matrix; `mixMap` defined on matrix units with `MapIntegrable`; reason: a linear map is determined by its values on matrix units, and the Choi map is a linear bijection, so this is the Borel structure of the finite-dimensional topology and the Bochner integral of the maps
--   - encoding: 𝒩 ≤_CP ℳ → `CPLE 𝒩 ℳ`: ℳ − 𝒩 completely positive (`MatrixMap.IsCompletelyPositive`); reason: the paper's definition (p. 11)
--   - encoding: Tr_{n−k} traces out n − k of the n systems → `ptraceLast` traces out the last n − k sites; reason: the paper fixes positions k+1, …, n in (58)-(59); under permutation invariance the choice does not matter
--   - encoding: ε with (1 − ε)X ≤ Y and ε ≤ bound → ∃ ε, ε ≤ bound ∧ (Y − (1 − ε)X) positive semidefinite; reason: the operator order X ≤ Y is positive semidefiniteness of Y − X; ε is existentially quantified with the printed bound
--   - encoding: the bound (8) at n = 0 → real division with Lean's x/0 = 0; reason: n = 0 forces k = 0, where every term of (8) is 0 in both readings
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Theorem 2, p. 5

import Mathlib
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_d6.hex_7f.Def_DeFinettiAnyDist_Channels
import Definitions.hex_c7.hex_b0.Def_DeFinettiAnyDist_ChannelSetting

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace DeFinettiAnyDist

/-- **Theorem 2** (Standard de Finetti representation for channels; arXiv:2609.40343v1,
Theorem 2, p. 5). Fix `0 ≤ k ≤ n`, `A = ℂ^{d_A}`, `B = ℂ^{d_B}` (`d_A, d_B ≥ 1`), and let
`𝒩^{(n)} ∈ CPTP(A^n, B^n)` be permutation-covariant (60) (no no-signalling assumption). Let
`Tr_{n-k} 𝒩^{(n)} = 𝒩^{(k)} ∈ CPTP(A^k, B^k)` be the reduced channel (59). Then there is a
probability measure `ν_{nk}` on `CPTP(A, B)` with
`(1 - ε_{nk}) Tr_{n-k} 𝒩^{(n)} ≤_CP ∫ Φ^{⊗k} dν_{nk}(Φ)` (7) for some `ε_{nk}` with
`ε_{nk} ≤ d_A²d_B²k/n + 2d_A k √((d_A²d_B² - 1)/(n + d_A²d_B² - 1)) + d_A²k²/(n + d_A²d_B² - 1)` (8). -/
theorem theorem_2 (dA dB n k : ℕ) (hdA : 1 ≤ dA) (hdB : 1 ≤ dB) (hkn : k ≤ n)
    (N : MatrixMap (Fin n → Fin dA) (Fin n → Fin dB) ℂ) (hN : IsChannel N)
    (hcov : IsPermCovariant N) :
    ∃ (ν : Measure (Channel (Fin dA) (Fin dB))) (ε : ℝ),
      IsProbabilityMeasure ν ∧ MapIntegrable ν (fun Φ => chanPow k Φ.1) ∧
      ε ≤ stdChanBound dA dB n k ∧
      CPLE (((1 - ε : ℝ) : ℂ) • reducedChannel hkn N) (mixMap ν (fun Φ => chanPow k Φ.1)) := by sorry

end DeFinettiAnyDist
