-- Prove2me | Theorems.hex_d7.hex_48.Thm_DeFinettiAnyDist_proposition_1
-- name    : DeFinettiAnyDist.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:17.048207+00:00
-- url     : https://prove2.me/theorems/d748ccf9-d740-50c1-a598-2e16572b133d
-- title:
--   Proposition 1 — Choi-compatible almost-iid domination with exponentially small discarded mass
-- statement:
--   **Proposition 1.** Fix integers $0\le r\le k\le n$, $d_A,d_B\ge1$, $E\simeq AB$, and let $J^{(n)}$ be the Choi state of a permutation-covariant and no-signalling channel $\mathcal N^{(n)}_{A'^n\to B^n}\in\mathrm{CPTP}(A'^n,B^n)$. Its reduced channel from $A'^k$ to $B^k$ is defined via (59), with Choi state $J^{(k)}$. With $a_{nk}$ and $\{L_j\}_{j=0}^k$ defined in (102) and (103) (integrals over $\mathcal P_{ABE}(\tau_A)$ as in (98)), let
--   $$L_{>r}:=\sum_{j=r+1}^kL_j,\qquad\eta_{nkr}:=(1+2d_k\|L_{>r}\|_\infty)^{-1},\qquad(123)$$
--   where $d_k=\dim\operatorname{Sym}^k(ABE)$, with the convention $L_{>k}=0$. Then there exist a probability measure $\mu_{nkr}$ on $\mathcal P_{ABE}(\tau_A)$ and, for every $\hat\phi\in\mathcal P_{ABE}(\tau_A)$, a permutation-invariant state $\omega^{(k)}_{\hat\phi}$ on $(ABE)^k$ satisfying $\omega^{(k)}_{\hat\phi,A^k}=\tau_A^{\otimes k}$, such that
--   $$\eta_{nkr}J^{(k)}\le\int_{\mathcal P_{ABE}(\tau_A)}\operatorname{Tr}_{E^k}[P^{(k,r)}_{\hat\phi}\omega^{(k)}_{\hat\phi}P^{(k,r)}_{\hat\phi}]\,d\mu_{nkr}(\hat\phi),\qquad(124)$$
--   and
--   $$\int_{\mathcal P_{ABE}(\tau_A)}\operatorname{Tr}[(\mathbb 1_{(ABE)^k}-P^{(k,r)}_{\hat\phi})\omega^{(k)}_{\hat\phi}]\,d\mu_{nkr}(\hat\phi)\le\eta_{nkr}d_{n-k}(k/n)^{r+1}.\qquad(125)$$
--   Both inequalities hold for the same $\mu_{nkr}$ and $\omega^{(k)}_{\hat\phi}$.
--
--   Differences from the source:
--   - encoding: integrals over 𝒫_ABE(τ_A) with the measure dφ̂ of (98) → integrals ∫ f((𝟙 ⊗ U)φ̂_0) dU against a Haar measure on U(BE), for every reference φ̂_0 ∈ 𝒫_ABE(τ_A); reason: this is definition (98) verbatim; the paper notes it is independent of φ̂_0, so stating it for every φ̂_0 is the same
--   - encoding: a_nk and L_j defined with an arbitrary fixed ψ̂ ∈ 𝒫_ABE(τ_A) → `aCoef`/`LCoef` take ψ̂ as an argument and the statement holds for every ψ̂ ∈ 𝒫_ABE(τ_A); reason: the paper fixes an arbitrary ψ̂ and shows the quantities do not depend on it (102), (105)
--   - encoding: E ≃ AB, ABE → E = Fin d_A × Fin d_B, ABE indexed by Fin d_A × (Fin d_B × (Fin d_A × Fin d_B)) (R = BE); reason: Section 5.2 setup, p. 22
--   - encoding: the normalized Haar (unitarily invariant) measure dφ on pure states / dU on U(·) → any probability measure with the invariance property (`IsUniformPure`, `IsHaarUnitary`); reason: these invariant probability measures exist and are unique, so quantifying over them is the same as using the Haar measure
--   - encoding: operator-valued integrals ∫ X dμ (Bochner) → entrywise integrals `matInt` together with entrywise integrability `MatIntegrable` in the conclusion; reason: in a finite-dimensional matrix space the Bochner integral is computed entrywise; asserting integrability excludes the junk value 0 of a non-integrable integral
--   - encoding: Tr_{n−k} traces out n − k of the n systems → `ptraceLast` traces out the last n − k sites; reason: the paper fixes positions k+1, …, n in (58)-(59); under permutation invariance the choice does not matter
--   - encoding: a probability measure on 𝒫_ABE(τ_A) → a probability measure on vectors of ABE concentrated on 𝒫_ABE(τ_A); reason: the same measures
--   - encoding: (k/n)^{r+1} at n = 0 → real division with x/0 = 0; reason: n = 0 forces k = 0, where P^{(0,r)} = 𝟙 and both sides of (125) are 0
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Proposition 1, p. 31

import Mathlib
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_1d.hex_4b.Def_DeFinettiAnyDist_AlmostIID
import Definitions.hex_d6.hex_7f.Def_DeFinettiAnyDist_Channels
import Definitions.hex_c7.hex_b0.Def_DeFinettiAnyDist_ChannelSetting

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace DeFinettiAnyDist

/-- **Proposition 1** (arXiv:2609.40343v1, Proposition 1, pp. 31-32). Fix integers
`0 ≤ r ≤ k ≤ n`; `A = ℂ^{d_A}`, `B = ℂ^{d_B}`, `E ≃ AB`; let `J^{(n)}` be the Choi state of a
permutation-covariant and no-signalling channel `𝒩^{(n)} ∈ CPTP(A'^n, B^n)` and `J^{(k)}` the Choi
state of its reduced channel (59). With `a_{nk}`, `L_j` of (102)-(103) (integrals over
`𝒫_{ABE}(τ_A)` as in (98), reference `φ̂_0`, fixed `ψ̂ ∈ 𝒫_{ABE}(τ_A)`),
`L_{>r} = Σ_{j=r+1}^{k} L_j` (`L_{>k} = 0`) and `η_{nkr} = (1 + 2d_k‖L_{>r}‖_∞)^{-1}` (123),
`d_k = dim Sym^k(ABE)`, there exist a probability measure `μ_{nkr}` on `𝒫_{ABE}(τ_A)` and, for every
`φ̂ ∈ 𝒫_{ABE}(τ_A)`, a permutation-invariant state `ω^{(k)}_φ̂` on `(ABE)^k` with
`ω^{(k)}_{φ̂,A^k} = τ_A^{⊗k}`, such that
`η_{nkr} J^{(k)} ≤ ∫ Tr_{E^k}[P^{(k,r)}_φ̂ ω^{(k)}_φ̂ P^{(k,r)}_φ̂] dμ_{nkr}(φ̂)` (124) and
`∫ Tr[(𝟙 - P^{(k,r)}_φ̂) ω^{(k)}_φ̂] dμ_{nkr}(φ̂) ≤ η_{nkr} d_{n-k} (k/n)^{r+1}` (125). -/
theorem proposition_1 (dA dB n k r : ℕ) (hdA : 1 ≤ dA) (hdB : 1 ≤ dB) (hrk : r ≤ k) (hkn : k ≤ n)
    (N : MatrixMap (Fin n → Fin dA) (Fin n → Fin dB) ℂ) (hN : IsChannel N)
    (hcov : IsPermCovariant N) (hns : IsNoSignalling N)
    (μU : Measure (Matrix.unitaryGroup (Fin dB × (Fin dA × Fin dB)) ℂ)) (hμU : IsHaarUnitary μU)
    (φ0 ψ : Fin dA × (Fin dB × (Fin dA × Fin dB)) → ℂ) (hφ0 : IsPurifTau φ0) (hψ : IsPurifTau ψ) :
    ∃ (μ : Measure (Fin dA × (Fin dB × (Fin dA × Fin dB)) → ℂ))
      (ω : (Fin dA × (Fin dB × (Fin dA × Fin dB)) → ℂ) →
        Matrix (Fin k → Fin dA × (Fin dB × (Fin dA × Fin dB)))
          (Fin k → Fin dA × (Fin dB × (Fin dA × Fin dB))) ℂ),
      IsProbabilityMeasure μ ∧ (∀ᵐ φ ∂μ, IsPurifTau φ) ∧
      (∀ φ, IsPurifTau φ →
        IsState (ω φ) ∧ IsPermInvariant (ω φ) ∧ ptraceSitesR (ω φ) = tpow k (tau (Fin dA))) ∧
      MatIntegrable μ (fun φ => trE (almostProj k r φ * ω φ * almostProj k r φ)) ∧
      Integrable (fun φ => deltaMass k r φ (ω φ)) μ ∧
      (matInt μ (fun φ => trE (almostProj k r φ * ω φ * almostProj k r φ)) -
        ((etaCoef μU φ0 ψ n k r : ℝ) : ℂ) • choiSites (reducedChannel hkn N)).PosSemidef ∧
      ∫ φ, deltaMass k r φ (ω φ) ∂μ ≤
        etaCoef μU φ0 ψ n k r * (symDim (dA * dB * (dA * dB)) (n - k) : ℝ) *
          ((k : ℝ) / n) ^ (r + 1) := by sorry

end DeFinettiAnyDist
