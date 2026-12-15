-- Prove2me | Theorems.hex_6a.hex_ce.Thm_EisertEntQIT_ClassicalInfo_proposition_5_8
-- name    : EisertEntQIT.ClassicalInfo.proposition_5_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T14:24:38.569631+00:00
-- url     : https://prove2.me/theorems/6ace03b9-1021-56b6-87e9-c977e7d563ea
-- title:
--   Proposition 5.8 — for mixtures of pure states, $\Delta E_R=\sum_ip_iE_R(\sigma_i)-E_R(\sum_ip_i\sigma_i)\le\Delta I=S(\sum_ip_i\sigma_i)$
-- statement:
--   Let $\sigma_1,\dots,\sigma_n\in\mathcal S(\mathcal H)$, $\mathcal H=\mathcal H_A\otimes\mathcal H_B$ finite-dimensional, be pure states with probabilities $p_1,\dots,p_n$ ($p_i\ge0$, $\sum_ip_i=1$), and let
--   $$\Delta E_R=\sum_{i=1}^np_iE_R(\sigma_i)-E_R\Big(\sum_{i=1}^np_i\sigma_i\Big)\quad(5.81),\qquad \Delta I=S\Big(\sum_{i=1}^np_i\sigma_i\Big)\quad(5.82).$$
--   Then $\Delta E_R/\Delta I\le1$ (5.83), stated as
--   $$\sum_{i=1}^np_iE_R(\sigma_i)\le E_R\Big(\sum_ip_i\sigma_i\Big)+S\Big(\sum_ip_i\sigma_i\Big).$$
--   Here $E_R(\sigma)=\min_{\rho\text{ separable}}S(\sigma\|\rho)$ and $S$ is the von Neumann entropy, both in bits.
--
--   Differences from the source:
--   - encoding: ΔE_R/ΔI ≤ 1 → ∑_i p_i E_R(σ_i) ≤ E_R(∑_i p_iσ_i) + S(∑_i p_iσ_i) in EReal; reason: no division (ΔI = 0 when all σ_i coincide) and no EReal subtraction; equivalent wherever the ratio is defined
--   - encoding: E_R(σ) = min_{ρ∈D(H)} S(σ‖ρ) → infimum in EReal of the published qRelEntropy over separable ρ; reason: the minimum is attained (p. 22); same value
--   - encoding: pure states σ_i ∈ S(H) → density operators with σ_i² = σ_i (IsPureState); reason: a state is pure iff it is a projection
--   - encoding: log (ebits), S(ρ) = −tr[ρ log ρ] → Real.logb 2; published vnEntropy (bits); reason: the book uses base-2 logarithms for entropies and ebits (p. 12)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 5.8, p. 100

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_21.hex_7d.Def_EisertEntQIT_ClassicalInfo_Basic

namespace EisertEntQIT.ClassicalInfo

open ShadowTomography.QuantumLB

/-- **Proposition 5.8** (Eisert, *Entanglement in Quantum Information Theory*,
arXiv:quant-ph/0610253v1, Proposition 5.8, p. 100, PDF 110).

Let `σ_1, …, σ_n ∈ S(H)` be pure states of `H = H_A ⊗ H_B` with probabilities `p_1, …, p_n`, and let
`ΔE_R = ∑_i p_i E_R(σ_i) − E_R(∑_i p_i σ_i)` (5.81) and `ΔI = S(∑_i p_i σ_i)` (5.82). Then
`ΔE_R/ΔI ≤ 1` (5.83), stated as `∑_i p_i E_R(σ_i) ≤ E_R(∑_i p_i σ_i) + S(∑_i p_i σ_i)`. -/
theorem proposition_5_8 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n : ℕ) (p : Fin n → ℝ) (σ : Fin n → Matrix (a × b) (a × b) ℂ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hσ : ∀ i, IsPureState (σ i)) :
    ∑ i, ((p i : ℝ) : EReal) * EisertEntQIT.ModifiedREE.relEntEnt (σ i) ≤
      EisertEntQIT.ModifiedREE.relEntEnt (∑ i, (p i : ℂ) • σ i) + ((vnEntropy (∑ i, (p i : ℂ) • σ i) : ℝ) : EReal) := by sorry

end EisertEntQIT.ClassicalInfo
