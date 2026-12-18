-- Prove2me | Theorems.hex_aa.hex_be.Thm_DeFinettiAnyDist_lemma_1
-- name    : DeFinettiAnyDist.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:01.810316+00:00
-- url     : https://prove2.me/theorems/aabe2a2e-6f44-54a7-8944-b034c5090282
-- title:
--   Lemma 1 — Haar-averaged defect-sector projectors act as scalars on the symmetric subspace
-- statement:
--   **Lemma 1.** Let $\dim\mathcal H=D\ge1$ and let $d\phi$ be the normalized Haar measure on pure states. For every $0\le j\le k\le n$, with $\Pi^{(k)}_{\phi,j}$ defined in (25) (on the first $k$ systems),
--   $$P^{(n)}_{\mathrm{sym}}\Big(\int\Pi^{(k)}_{\phi,j}\otimes|\phi\rangle\langle\phi|^{\otimes(n-k)}d\phi\Big)=\Big(\int\Pi^{(k)}_{\phi,j}\otimes|\phi\rangle\langle\phi|^{\otimes(n-k)}d\phi\Big)P^{(n)}_{\mathrm{sym}}=\frac1{d_n}\frac{\binom kj}{\binom nj}\binom{D+j-2}{j}P^{(n)}_{\mathrm{sym}}.\qquad(29)$$
--
--   Differences from the source:
--   - encoding: ℋ a finite-dimensional Hilbert space → ℋ = α → ℂ for a nonempty finite index type α (D = card α ≥ 1); reason: standing assumption of Section 3 (p. 10); a Hilbert space carrying states is nonzero
--   - encoding: the normalized Haar (unitarily invariant) measure dφ on pure states / dU on U(·) → any probability measure with the invariance property (`IsUniformPure`, `IsHaarUnitary`); reason: these invariant probability measures exist and are unique, so quantifying over them is the same as using the Haar measure
--   - encoding: the operator-valued integral → entrywise integral `matInt`; reason: the Bochner integral of a matrix-valued function is entrywise; the integrand is bounded and continuous, and the statement is an equality, so no junk value can make it hold
--   - encoding: binomial C(D + j − 2, j) → natural-number binomial with truncated subtraction, cast to ℝ; reason: at D = 1 it gives 1 for j = 0 and 0 for j ≥ 1, the correct value (both sides vanish for j ≥ 1)
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Lemma 1, p. 13

import Mathlib
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_1d.hex_4b.Def_DeFinettiAnyDist_AlmostIID

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace DeFinettiAnyDist

/-- **Lemma 1** (arXiv:2609.40343v1, Lemma 1, p. 13). Let `ℋ = α → ℂ` with `dim ℋ = D ≥ 1` and let
`dφ` be the normalized unitarily invariant measure on pure states. For every `0 ≤ j ≤ k ≤ n`,
with `Π^{(k)}_{φ,j}` of Eq. (25) on the first `k` sites and `|φ⟩⟨φ|^{⊗(n-k)}` on the last `n - k`
sites,
`P^{(n)}_sym (∫ Π^{(k)}_{φ,j} ⊗ |φ⟩⟨φ|^{⊗(n-k)} dφ) = (∫ Π^{(k)}_{φ,j} ⊗ |φ⟩⟨φ|^{⊗(n-k)} dφ) P^{(n)}_sym
  = (1/d_n) · C(k,j)/C(n,j) · C(D+j-2, j) · P^{(n)}_sym`. -/
theorem lemma_1 {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (n k j : ℕ) (hjk : j ≤ k) (hkn : k ≤ n) (μφ : Measure (α → ℂ)) (hμ : IsUniformPure μφ) :
    symProj α n * matInt μφ (fun φ => kronSites hkn (defectProj k j φ) (tpow (n - k) (proj φ))) =
        matInt μφ (fun φ => kronSites hkn (defectProj k j φ) (tpow (n - k) (proj φ))) *
          symProj α n ∧
      matInt μφ (fun φ => kronSites hkn (defectProj k j φ) (tpow (n - k) (proj φ))) *
          symProj α n =
        (((1 / (symDim (Fintype.card α) n : ℝ)) * ((Nat.choose k j : ℝ) / Nat.choose n j) *
            (Nat.choose (Fintype.card α + j - 2) j : ℝ) : ℝ) : ℂ) • symProj α n := by sorry

end DeFinettiAnyDist
