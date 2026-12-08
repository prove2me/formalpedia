-- Prove2me | Theorems.hex_4c.hex_f8.Thm_ShadowIncapacity_claim_Q_MH_zero
-- name    : ShadowIncapacity.claim_Q_MH_zero
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:11.952541+00:00
-- url     : https://prove2.me/theorems/4cf803a1-9db0-5b72-80fd-208b290bd0d2
-- title:
--   Unnumbered claim after Theorem S24 — Q(M_H) = 0, and Tr(Φ_K ζ) ≤ 1/K for PPT states
-- statement:
--   $Q(M_H)=0$. Moreover, for every $K\ge1$ and every state $\zeta$ on two $K$-dimensional systems with $\zeta^{T_B}\succeq0$, $\operatorname{Tr}(\Phi_K\zeta)=\frac1K\operatorname{Tr}(F_K\zeta^{T_B})\le\frac1K$, where $\Phi_K$ is the normalized maximally entangled projector and $F_K$ the swap.
--
--   Differences from the source:
--   - reading: P, Q the operational unassisted capacities, identified with (S5), (S8) by the quoted coding theorems [29–31] → Pcap, Qcap := sup over n ≥ 1 of P⁽¹⁾(N^{⊗n})/n, Q⁽¹⁾(N^{⊗n})/n (EReal suprema); reason: the paper uses these formulas through quoted coding theorems it does not prove; for P this is the second form of (S8), for Q the limit (S5) equals the supremum by superadditivity
--   - encoding: S(E)_ω, I(U;E)_ω computed with the isometric extension V → S(E) computed as S(RB) of (id_R ⊗ N)(ψ_RA) for the canonical purification ψ_RA; reason: ω_RBE is pure, so S(E) = S(RB) for every V; same values
--   - encoding: Tr(Φ_K ζ) ≤ 1/K for a real-valued trace → the real part of Tr(Φ_K ζ) compared with 1/K, together with the complex identity Tr(Φ_K ζ) = (1/K)Tr(F_K ζ^{T_B}); reason: Tr(Φ_K ζ) is real for a state ζ; same instances
--   - encoding: a decoded PPT state ζ on two K-dimensional systems → the hypothesis 1 ≤ K for ζ on Fin K × Fin K; reason: K = 0 has no states and makes 1/K undefined; a nondegeneracy condition only
-- source:
--   arXiv:2607.24693v3, Unnumbered claim after Theorem S24 (Q(M_H) = 0), p. S28, PDF 37

import Mathlib
import Definitions.hex_3e.hex_f3.Def_ShadowIncapacity_Entropy
import Definitions.hex_82.hex_32.Def_ShadowIncapacity_PPTPartner

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Unnumbered claim after Theorem S24** (arXiv:2607.24693v3, p. S28). `Q(M_H) = 0`; and for every
`K ≥ 1` and every PPT state `ζ` on two `K`-dimensional systems,
`Tr(Φ_K ζ) = (1/K) Tr(F_K ζ^{T_B}) ≤ 1/K`, with `Φ_K` the normalized maximally entangled projector and
`F_K` the swap. -/
theorem claim_Q_MH_zero :
    Qcap MH = 0 ∧
    ∀ K : ℕ, 1 ≤ K → ∀ ζ : Op (Fin K × Fin K), IsDensity ζ → (ptB ζ).PosSemidef →
      (maxEnt (Fin K) * ζ).trace = (1 / (K : ℂ)) * (swapOp (Fin K) * ptB ζ).trace ∧
      (maxEnt (Fin K) * ζ).trace.re ≤ 1 / (K : ℝ) := by sorry

end ShadowIncapacity
