-- Prove2me | Theorems.hex_5a.hex_0c.Thm_CoherentQLDPC_theorem_18
-- name    : CoherentQLDPC.theorem_18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:24.09268+00:00
-- url     : https://prove2.me/theorems/5a0c69ba-4a3d-536e-a769-2e7923e86cf3
-- title:
--   Theorem 18 — minimum-weight decoding threshold for local coherent errors
-- statement:
--   Take the code family of Theorem 14, $\kappa=\ell(w-1)$, $\chi_{\rm MW}=\max\{1,e\kappa\}$, and
--   $$\rho_{\rm MW}(\eta)=\chi_{\rm MW}\,2^D(2\sin|\eta|)^{1/(2r)}.$$
--   For a minimum-weight decoder $R^{\rm MW}$ let $\varepsilon^{\rm MW}_n(U,\eta)=\tfrac12\|R^{\rm MW}\circ\mathcal M\circ\mathrm{Ad}_U\circ\mathcal E-\mathrm{id}_A\|_\diamond$.
--
--   **Theorem 18 (minimum-weight decoding threshold).**
--
--   1. For every member, every $|\eta|\le\pi/2$ with $\rho=\rho_{\rm MW}(\eta)<1$ and every local coherent error $U$ of depth $D$ and support bound $r$,
--   $$\varepsilon^{\rm MW}_n(U,\eta)\le\frac{2n}{\chi_{\rm MW}(1-\rho)}\,\rho^{\,d_n}.$$
--   2. If $d_n\ge c_d\log n$ for every member ($c_d>0$), then $\lim_{n\to\infty}\sup_U\varepsilon^{\rm MW}_n(U,\eta)=0$ for every
--   $$|\eta|<\eta^{\rm MW}_{\rm th}=\arcsin\Big[\tfrac12\Big(\frac{e^{-1/c_d}}{2^D\chi_{\rm MW}}\Big)^{2r}\Big].$$
--   3. If $d_n/\log n\to\infty$, the same limit holds for every $|\eta|<\arcsin\big[1/(2(2^D\chi_{\rm MW})^{2r})\big]$.
--
--   The bounds hold for every choice of minimum-weight corrections and every admissible extension of the decoder, which depends only on the code and the measured syndrome.
--
--   Differences from the source:
--   - generalization: a code family with one member for each block length n, n → ∞ → a sequence of codes indexed by i with block lengths N i → ∞; reason: every family of the paper is such a sequence (N i = the i-th block length); the statements only use the members and n → ∞
--   - generalization: d_n is the distance of the n-th code → any d_i ≥ 1 such that every Pauli of weight < d_i commuting with all generators acts on the code space as a scalar; reason: the true distance satisfies this (and is ≥ 1); the bounds decrease in d_i, so the statement with the true distance follows
--   - generalization: gates e^{−iηh} with 1 ≤ |supp h| ≤ r, supports pairwise disjoint within a layer → each location has a designated support S_α (nonempty, |S_α| ≤ r, pairwise disjoint within a layer) on which h_α is supported; H and S_B are built from the S_α; reason: taking S_α = supp h_α gives exactly the paper's class; the arguments use only the sets S_α
--   - reading: d_n = Ω(log n) for every n; d_n = ω(log n) → clause hypotheses: d_i ≥ c_d log N_i for every i with c_d > 0, resp. d_i / log N_i → ∞; reason: these are the forms used by the two cases of the threshold formula
--   - generalization: (C40) under d_n = Ω(log n) → (C40) for every |η| ≤ π/2 with ρ_MW(η) < 1, without the distance-growth hypothesis; reason: (C37) and (C39) hold for every allowed U whenever ρ_MW < 1
--   - reading: R^MW: a fixed minimum-weight correction C_s per syndrome, decoded with V† and extended arbitrarily to a CPTP map → every choice of minimum-weight corrections C_s and every CPTP map R with R(|s⟩⟨s| ⊗ Π_s Y Π_s) = R_s(Y); reason: the decoder is not unique; the statement holds for each admissible choice
--   - encoding: sup_U ε ≤ b and lim_{n→∞} sup_U ε = 0 → ∀ U, ε ≤ b, and ∀ ε > 0 ∃ i₀ ∀ i ≥ i₀ ∀ U, ε ≤ ε; reason: the bound uniform in U is the bound on the supremum, and the uniform limit is lim sup_U = 0
--   - encoding: logical errors and diamond norms as real numbers → values in [0, ∞] (ℝ≥0∞) and bounds through ENNReal.ofReal; reason: all quantities are finite and nonnegative; no instance changes
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Theorem 18, eqs. (C38)–(C42), p. 18

import Mathlib
import Definitions.hex_d1.hex_7e.Def_CoherentQLDPC_MinWeight

open Matrix Filter
open scoped ENNReal

namespace CoherentQLDPC

/-- **Theorem 18 (minimum-weight decoding threshold)**, arXiv:2609.20537v1, p. 18. Same code family
as in Theorem 14; `χ_MW = max{1, eℓ(w − 1)}`, `ρ_MW(η) = χ_MW 2^D (2 sin|η|)^{1/(2r)}` (C38).
(a) For every member, every `|η| ≤ π/2` with `ρ_MW(η) < 1`, every local coherent error `U` of depth
`D` and support bound `r`, every choice of minimum-weight corrections and every minimum-weight
decoder `R^MW` extending them, `ε^MW_n(U, η) ≤ 2n ρ_MW^{d_n}/(χ_MW(1 − ρ_MW))` (C40);
(b) `lim_n sup_U ε^MW_n(U, η) = 0` (C42) for every `|η| < η^MW_th`, with
`η^MW_th = arcsin[½(e^{−1/c_d}/(2^D χ_MW))^{2r}]` if `d_n ≥ c_d log n` and
`η^MW_th = arcsin[1/(2(2^D χ_MW)^{2r})]` if `d_n / log n → ∞` (C41). -/
theorem theorem_18 (w ℓ D r : ℕ) (hw : 1 ≤ w) (hℓ : 1 ≤ ℓ) (hD : 1 ≤ D) (hr : 1 ≤ r)
    (N : ℕ → ℕ) (C : (i : ℕ) → StabilizerCode (N i)) (d : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (hC : ∀ i, (C i).IsValid) (hLDPC : ∀ i, (C i).IsLDPC w ℓ)
    (hd : ∀ i, 1 ≤ d i ∧ (C i).DistanceAtLeast (d i)) :
    (∀ (i : ℕ) (η : ℝ), |η| ≤ Real.pi / 2 → chiMW w ℓ * lambdaMW D r (2 * Real.sin |η|) < 1 →
      ∀ (U : Circuit (N i) D r) (Cs : (C i).Syn → PauliWord (N i)), (C i).IsMWCorrection Cs →
        ∀ R, (C i).IsMWRecovery Cs R →
          (C i).decErr R ((C i).channelU (U.unitary η)) ≤
            ENNReal.ofReal (2 * N i / (chiMW w ℓ * (1 - chiMW w ℓ * lambdaMW D r (2 * Real.sin |η|)))
              * (chiMW w ℓ * lambdaMW D r (2 * Real.sin |η|)) ^ d i)) ∧
    (∀ cd : ℝ, 0 < cd → (∀ i, cd * Real.log (N i) ≤ d i) →
      ∀ η : ℝ, |η| < Real.arcsin ((1 / 2) * (Real.exp (-(1 / cd)) / (2 ^ D * chiMW w ℓ)) ^ (2 * r)) →
        ∀ ε : ℝ, 0 < ε → ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ (U : Circuit (N i) D r)
          (Cs : (C i).Syn → PauliWord (N i)), (C i).IsMWCorrection Cs →
            ∀ R, (C i).IsMWRecovery Cs R →
              (C i).decErr R ((C i).channelU (U.unitary η)) ≤ ENNReal.ofReal ε) ∧
    (Tendsto (fun i => (d i : ℝ) / Real.log (N i)) atTop atTop →
      ∀ η : ℝ, |η| < Real.arcsin (1 / (2 * (2 ^ D * chiMW w ℓ) ^ (2 * r))) →
        ∀ ε : ℝ, 0 < ε → ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ (U : Circuit (N i) D r)
          (Cs : (C i).Syn → PauliWord (N i)), (C i).IsMWCorrection Cs →
            ∀ R, (C i).IsMWRecovery Cs R →
              (C i).decErr R ((C i).channelU (U.unitary η)) ≤ ENNReal.ofReal ε) := by sorry

end CoherentQLDPC
