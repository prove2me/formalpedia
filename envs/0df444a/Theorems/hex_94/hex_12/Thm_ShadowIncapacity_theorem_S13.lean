-- Prove2me | Theorems.hex_94.hex_12.Thm_ShadowIncapacity_theorem_S13
-- name    : ShadowIncapacity.theorem_S13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:17.994362+00:00
-- url     : https://prove2.me/theorems/941240d3-82ac-5d31-8daf-11e420dc87ed
-- title:
--   Theorem S13 — (Λᶜ)^{⊗n} dominates Λ^{⊗n} in relative entropy; P⁽¹⁾(Λ^{⊗n}) = Q⁽¹⁾(Λ^{⊗n}) = 0 and P(Λ) = Q(Λ) = 0
-- statement:
--   For every finite-dimensional reference $R$, every $n\ge1$ and all states $\rho_{RA^n},\sigma_{RA^n}$ with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$,
--   $$D\big((\mathrm{id}_R\otimes(\Lambda^c)^{\otimes n})(\rho)\,\big\|\,(\mathrm{id}_R\otimes(\Lambda^c)^{\otimes n})(\sigma)\big)\ge D\big((\mathrm{id}_R\otimes\Lambda^{\otimes n})(\rho)\,\big\|\,(\mathrm{id}_R\otimes\Lambda^{\otimes n})(\sigma)\big)\quad\text{(S86)},$$
--   with $\Lambda^c:L(\mathbb C^3)\to L(\mathbb C^4)$ the complement (S68). Moreover $P^{(1)}(\Lambda^{\otimes n})=Q^{(1)}(\Lambda^{\otimes n})=0$ for every $n\ge1$ (S87), and $P(\Lambda)=Q(\Lambda)=0$ (S88).
--
--   Differences from the source:
--   - encoding: every finite-dimensional reference system R → R = Fin r (ℂ^r) for every r : ℕ, as the first tensor factor; reason: every finite-dimensional Hilbert space is isomorphic to some ℂ^r; same instances
--   - encoding: A^n = A_1 ⋯ A_n with A ≃ ℂ³ → the index type Fin n → Fin 3 (and Fin n → Fin 4 for E^n); reason: the standard basis of (ℂ³)^{⊗n}; same instances
--   - encoding: relative entropy D with value +∞ off support → EReal-valued relEnt (⊤ off support), base 2; reason: Lean convention; same instances
--   - reading: P, Q the operational unassisted capacities, identified with (S5), (S8) by the quoted coding theorems [29–31] → Pcap, Qcap := sup over n ≥ 1 of P⁽¹⁾(N^{⊗n})/n, Q⁽¹⁾(N^{⊗n})/n (EReal suprema); reason: the paper uses these formulas through quoted coding theorems it does not prove; for P this is the second form of (S8), for Q the limit (S5) equals the supremum by superadditivity
--   - encoding: S(E)_ω, I(U;E)_ω computed with the isometric extension V → S(E) computed as S(RB) of (id_R ⊗ N)(ψ_RA) for the canonical purification ψ_RA; reason: ω_RBE is pure, so S(E) = S(RB) for every V; same values
--   - encoding: P⁽¹⁾, Q⁽¹⁾ as the maximum over states (S4) and the supremum over finite ensembles {p(u), ρ^u}_{u∈U} (S7) → EReal suprema over density matrices, resp. over ensembles indexed by Fin k for every k : ℕ with weights ≥ 0 summing to 1; reason: every finite alphabet is in bijection with some Fin k; the maximum in (S4) is attained, so it equals the supremum; all values are real, so no junk value enters
-- source:
--   arXiv:2607.24693v3, Theorem S13, p. S17, PDF 26

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
import Definitions.hex_62.hex_72.Def_ShadowIncapacity_Qutrit

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Theorem S13** (Qutrit zero capacities; arXiv:2607.24693v3, p. S17). For every finite
reference `R`, every `n ≥ 1` and all states `ρ_{RA^n}, σ_{RA^n}` with `supp ρ ⊆ supp σ`,
`D((id_R ⊗ (Λ^c)^{⊗n})(ρ) ‖ (id_R ⊗ (Λ^c)^{⊗n})(σ)) ≥ D((id_R ⊗ Λ^{⊗n})(ρ) ‖ (id_R ⊗ Λ^{⊗n})(σ))`
(S86). Moreover `P^{(1)}(Λ^{⊗n}) = Q^{(1)}(Λ^{⊗n}) = 0` for `n ≥ 1` (S87), and consequently
`P(Λ) = Q(Λ) = 0` (S88). -/
theorem theorem_S13 :
    (∀ n : ℕ, 1 ≤ n → ∀ (r : ℕ) (ρ σ : Op (Fin r × (Fin n → Fin 3))),
      IsDensity ρ → IsDensity σ → SuppLE ρ σ →
        relEnt (ampR (tensorPow Λ n) ρ) (ampR (tensorPow Λ n) σ) ≤
          relEnt (ampR (tensorPow Λc n) ρ) (ampR (tensorPow Λc n) σ)) ∧
    (∀ n : ℕ, 1 ≤ n → P1 (tensorPow Λ n) = 0 ∧ Q1 (tensorPow Λ n) = 0) ∧
    Pcap Λ = 0 ∧ Qcap Λ = 0 := by sorry

end ShadowIncapacity
