-- Prove2me | Theorems.hex_51.hex_3d.Thm_CoherentQLDPC_theorem_19
-- name    : CoherentQLDPC.theorem_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:03.700484+00:00
-- url     : https://prove2.me/theorems/513d2948-c1c0-5ed9-867e-4ee718c52df3
-- title:
--   Theorem 19 — minimum-weight decoding threshold for local CPTP noise
-- statement:
--   Under the assumptions of Theorem 18, set $\rho_{\rm MW}(p)=2^D\chi_{\rm MW}(2p)^{1/(2r)}$, and let $\varepsilon^{\rm MW}_n(\Phi,p)=\tfrac12\|R^{\rm MW}\circ\mathcal M\circ\Phi\circ\mathcal E-\mathrm{id}_A\|_\diamond$ for local CPTP noise $\Phi$ of depth $D$, support bound $r$ and strength $p$.
--
--   **Theorem 19 (local CPTP noise threshold).**
--
--   1. For every member and every $0\le p\le1$ with $\rho=\rho_{\rm MW}(p)<1$,
--   $$\sup_\Phi\varepsilon^{\rm MW}_n(\Phi,p)\le\frac{2n}{\chi_{\rm MW}[1-\rho]}\,\rho^{\,d_n}.$$
--   2. If $d_n\ge c_d\log n$ for every member ($c_d>0$), then $\lim_{n\to\infty}\sup_\Phi\varepsilon^{\rm MW}_n(\Phi,p)=0$ for every $0\le p<p^{\rm MW}_{\rm th}=\tfrac12\big(e^{-1/c_d}/(2^D\chi_{\rm MW})\big)^{2r}$.
--   3. If $d_n/\log n\to\infty$, the same limit holds for every $0\le p<1/(2(2^D\chi_{\rm MW})^{2r})$.
--
--   Minimum-weight decoding thus also has a threshold against general local CPTP noise.
--
--   Differences from the source:
--   - generalization: a code family with one member for each block length n, n → ∞ → a sequence of codes indexed by i with block lengths N i → ∞; reason: every family of the paper is such a sequence (N i = the i-th block length); the statements only use the members and n → ∞
--   - generalization: d_n is the distance of the n-th code → any d_i ≥ 1 such that every Pauli of weight < d_i commuting with all generators acts on the code space as a scalar; reason: the true distance satisfies this (and is ≥ 1); the bounds decrease in d_i, so the statement with the true distance follows
--   - reading: d_n = Ω(log n) for every n; d_n = ω(log n) → clause hypotheses: d_i ≥ c_d log N_i for every i with c_d > 0, resp. d_i / log N_i → ∞; reason: these are the forms used by the two cases of the threshold formula
--   - generalization: (C47) under d_n = Ω(log n) → (C47) for every 0 ≤ p ≤ 1 with ρ_MW(p) < 1, without the distance-growth hypothesis; reason: the proof gives (C47) whenever ρ_MW(p) < 1
--   - reading: R^MW: a fixed minimum-weight correction C_s per syndrome, decoded with V† and extended arbitrarily to a CPTP map → every choice of minimum-weight corrections C_s and every CPTP map R with R(|s⟩⟨s| ⊗ Π_s Y Π_s) = R_s(Y); reason: the decoder is not unique; the statement holds for each admissible choice
--   - encoding: sup_U ε ≤ b and lim_{n→∞} sup_U ε = 0 → ∀ U, ε ≤ b, and ∀ ε > 0 ∃ i₀ ∀ i ≥ i₀ ∀ U, ε ≤ ε; reason: the bound uniform in U is the bound on the supremum, and the uniform limit is lim sup_U = 0
--   - encoding: logical errors and diamond norms as real numbers → values in [0, ∞] (ℝ≥0∞) and bounds through ENNReal.ofReal; reason: all quantities are finite and nonnegative; no instance changes
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Theorem 19, eqs. (C46)–(C49), p. 19

import Mathlib
import Definitions.hex_d1.hex_7e.Def_CoherentQLDPC_MinWeight

open Matrix Filter
open scoped ENNReal

namespace CoherentQLDPC

/-- **Theorem 19 (local CPTP noise threshold)**, arXiv:2609.20537v1, p. 19. Under the assumptions
of Theorem 18, `ρ_MW(p) = 2^D χ_MW (2p)^{1/(2r)}` (C46). (a) For every member and every
`0 ≤ p ≤ 1` with `ρ_MW(p) < 1`, every local CPTP noise `Φ` of depth `D`, support bound `r` and
strength `≤ p`, every choice of minimum-weight corrections and decoder,
`ε^MW_n(Φ, p) ≤ 2n ρ_MW(p)^{d_n}/(χ_MW[1 − ρ_MW(p)])` (C47); (b) `lim_n sup_Φ ε^MW_n(Φ, p) = 0`
for every `0 ≤ p < p^MW_th`, `p^MW_th = ½(e^{−1/c_d}/(2^D χ_MW))^{2r}` if `d_n ≥ c_d log n` and
`1/(2(2^D χ_MW)^{2r})` if `d_n / log n → ∞` (C48), (C49). -/
theorem theorem_19 (w ℓ D r : ℕ) (hw : 1 ≤ w) (hℓ : 1 ≤ ℓ) (hD : 1 ≤ D) (hr : 1 ≤ r)
    (N : ℕ → ℕ) (C : (i : ℕ) → StabilizerCode (N i)) (d : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (hC : ∀ i, (C i).IsValid) (hLDPC : ∀ i, (C i).IsLDPC w ℓ)
    (hd : ∀ i, 1 ≤ d i ∧ (C i).DistanceAtLeast (d i)) :
    (∀ (i : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 → chiMW w ℓ * lambdaMW D r (2 * p) < 1 →
      ∀ Φ : LocalNoise (N i) D r, Φ.StrengthLE p →
        ∀ (Cs : (C i).Syn → PauliWord (N i)), (C i).IsMWCorrection Cs →
          ∀ R, (C i).IsMWRecovery Cs R →
            (C i).decErr R ((C i).measure ∘ Φ.channel ∘ (C i).encode) ≤
              ENNReal.ofReal (2 * N i / (chiMW w ℓ * (1 - chiMW w ℓ * lambdaMW D r (2 * p)))
                * (chiMW w ℓ * lambdaMW D r (2 * p)) ^ d i)) ∧
    (∀ cd : ℝ, 0 < cd → (∀ i, cd * Real.log (N i) ≤ d i) →
      ∀ p : ℝ, 0 ≤ p → p < (1 / 2) * (Real.exp (-(1 / cd)) / (2 ^ D * chiMW w ℓ)) ^ (2 * r) →
        ∀ ε : ℝ, 0 < ε → ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ Φ : LocalNoise (N i) D r, Φ.StrengthLE p →
          ∀ (Cs : (C i).Syn → PauliWord (N i)), (C i).IsMWCorrection Cs →
            ∀ R, (C i).IsMWRecovery Cs R →
              (C i).decErr R ((C i).measure ∘ Φ.channel ∘ (C i).encode) ≤ ENNReal.ofReal ε) ∧
    (Tendsto (fun i => (d i : ℝ) / Real.log (N i)) atTop atTop →
      ∀ p : ℝ, 0 ≤ p → p < 1 / (2 * (2 ^ D * chiMW w ℓ) ^ (2 * r)) →
        ∀ ε : ℝ, 0 < ε → ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ Φ : LocalNoise (N i) D r, Φ.StrengthLE p →
          ∀ (Cs : (C i).Syn → PauliWord (N i)), (C i).IsMWCorrection Cs →
            ∀ R, (C i).IsMWRecovery Cs R →
              (C i).decErr R ((C i).measure ∘ Φ.channel ∘ (C i).encode) ≤ ENNReal.ofReal ε) := by sorry

end CoherentQLDPC
