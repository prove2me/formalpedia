-- Prove2me | Theorems.hex_5b.hex_f5.Thm_DeFinettiAnyDist_theorem_3
-- name    : DeFinettiAnyDist.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:16.870109+00:00
-- url     : https://prove2.me/theorems/5bf5b536-7b36-5b96-a35e-fb2f5f31244b
-- title:
--   Theorem 3 — exponential de Finetti representation for channels with almost-iid atoms
-- statement:
--   **Theorem 3 (Exponential de Finetti representation for channels).** Fix $1\le r\le k\le n$, $\dim A=d_A\ge1$, $\dim B=d_B\ge1$, and let $\mathcal N^{(n)}\in\mathrm{CPTP}(A^n,B^n)$ be both permutation-covariant (60) and no-signalling (61). Let $\operatorname{Tr}_{n-k}\mathcal N^{(n)}=\mathcal N^{(k)}$ be the reduced channel (59). Then there exist a probability measure $\nu_{nkr}$ on $\mathrm{CPTP}(A,B)$ and channels $\mathcal E^{(k,r)}_\Phi\in\mathrm{CPTP}(A^k,B^k)$ that are $\binom kr$-almost-iid along $\Phi$ (Definition 2), such that
--   $$(1-\varepsilon_{nkr})\operatorname{Tr}_{n-k}\mathcal N^{(n)}\le_{\mathrm{CP}}\int\mathcal E^{(k,r)}_\Phi\,d\nu_{nkr}(\Phi)\qquad(9)$$
--   for some $\varepsilon_{nkr}$ with
--   $$\varepsilon_{nkr}\le4(n+1)^{3d_A^2d_B^2/2-1}\exp\Big[-\frac{r+1}2\ln\Big(\frac{nr^2}{2d_A^4k^3}\Big)\Big].\qquad(10)$$
--   The statement covers every $d_A\ge1$, including $d_A=1$.
--
--   Differences from the source:
--   - encoding: CPTP(A, B), measure on CPTP(A, B), ∫ Φ^{⊗k} dν(Φ) → the published `MatrixMap` with `IsCompletelyPositive ∧ IsTracePreserving`; the Borel structure induced by the Choi matrix; `mixMap` defined on matrix units with `MapIntegrable`; reason: a linear map is determined by its values on matrix units, and the Choi map is a linear bijection, so this is the Borel structure of the finite-dimensional topology and the Bochner integral of the maps
--   - encoding: 𝒩 ≤_CP ℳ → `CPLE 𝒩 ℳ`: ℳ − 𝒩 completely positive (`MatrixMap.IsCompletelyPositive`); reason: the paper's definition (p. 11)
--   - encoding: Tr_{n−k} traces out n − k of the n systems → `ptraceLast` traces out the last n − k sites; reason: the paper fixes positions k+1, …, n in (58)-(59); under permutation invariance the choice does not matter
--   - encoding: ε with (1 − ε)X ≤ Y and ε ≤ bound → ∃ ε, ε ≤ bound ∧ (Y − (1 − ε)X) positive semidefinite; reason: the operator order X ≤ Y is positive semidefiniteness of Y − X; ε is existentially quantified with the printed bound
--   - encoding: the exponent 3d_A²d_B²/2 − 1 and ln → a real exponent (`Real.rpow`) and the natural logarithm `Real.log`; reason: ℕ division would truncate for odd d_A d_B; r ≥ 1 and k ≥ 1 keep the logarithm's argument positive
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Theorem 3, p. 5

import Mathlib
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_1d.hex_4b.Def_DeFinettiAnyDist_AlmostIID
import Definitions.hex_d6.hex_7f.Def_DeFinettiAnyDist_Channels
import Definitions.hex_c7.hex_b0.Def_DeFinettiAnyDist_ChannelSetting

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace DeFinettiAnyDist

/-- **Theorem 3** (Exponential de Finetti representation for channels; arXiv:2609.40343v1,
Theorem 3, pp. 5-6). Fix `1 ≤ r ≤ k ≤ n`, `A = ℂ^{d_A}`, `B = ℂ^{d_B}` (`d_A, d_B ≥ 1`), and let
`𝒩^{(n)} ∈ CPTP(A^n, B^n)` be permutation-covariant (60) and no-signalling (61), with reduced
channel `𝒩^{(k)} = Tr_{n-k} 𝒩^{(n)}` (59). Then there are a probability measure `ν_{nkr}` on
`CPTP(A, B)` and channels `ℰ^{(k,r)}_Φ ∈ CPTP(A^k, B^k)`, `(k r)`-almost-iid along `Φ`
(Definition 2), with `(1 - ε_{nkr}) Tr_{n-k} 𝒩^{(n)} ≤_CP ∫ ℰ^{(k,r)}_Φ dν_{nkr}(Φ)` (9) for some
`ε_{nkr} ≤ 4(n + 1)^{3d_A²d_B²/2 - 1} exp[-((r + 1)/2) ln(n r²/(2 d_A⁴ k³))]` (10). -/
theorem theorem_3 (dA dB n k r : ℕ) (hdA : 1 ≤ dA) (hdB : 1 ≤ dB) (hr : 1 ≤ r) (hrk : r ≤ k)
    (hkn : k ≤ n) (N : MatrixMap (Fin n → Fin dA) (Fin n → Fin dB) ℂ) (hN : IsChannel N)
    (hcov : IsPermCovariant N) (hns : IsNoSignalling N) :
    ∃ (ν : Measure (Channel (Fin dA) (Fin dB)))
      (ℰ : Channel (Fin dA) (Fin dB) → MatrixMap (Fin k → Fin dA) (Fin k → Fin dB) ℂ) (ε : ℝ),
      IsProbabilityMeasure ν ∧
      (∀ Φ : Channel (Fin dA) (Fin dB), IsChannel (ℰ Φ) ∧ IsAlmostIIDChannel k r Φ.1 (ℰ Φ)) ∧
      MapIntegrable ν ℰ ∧ ε ≤ expChanBound dA dB n k r ∧
      CPLE (((1 - ε : ℝ) : ℂ) • reducedChannel hkn N) (mixMap ν ℰ) := by sorry

end DeFinettiAnyDist
