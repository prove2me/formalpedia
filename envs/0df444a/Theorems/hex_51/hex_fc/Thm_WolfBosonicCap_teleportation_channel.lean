-- Prove2me | Theorems.hex_51.hex_fc.Thm_WolfBosonicCap_teleportation_channel
-- name    : WolfBosonicCap.teleportation_channel
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:52.906955+00:00
-- url     : https://prove2.me/theorems/51fcb1d9-811e-5033-ad2d-725ce155b3b0
-- title:
--   Eqs. (4)–(5) — teleportation through a centered Gaussian state is the Gaussian channel $\chi_{out}(\xi)=\chi_{in}(X\xi)\chi_\Gamma(\xi\oplus\Lambda X\xi)$
-- statement:
--   Let $\omega$ be a centered Gaussian state of $N_A+N_B$ modes, $N_A=N_B$, with covariance matrix $\Gamma=\begin{pmatrix}\Gamma_A&\Gamma_C\\\Gamma_C^T&\Gamma_B\end{pmatrix}$. Let $T_G$ be the standard teleportation protocol through $\omega$ with displacement matrix $\sqrt2X$. Then:
--
--   1. $T_G$ is a channel;
--   2. for every (not necessarily Gaussian) input $\rho$,
--   $$\chi_{T_G(\rho)}(\xi)=\chi_\rho(X\xi)\,\chi_\Gamma(\xi\oplus\Lambda X\xi),\qquad\Lambda=\mathrm{diag}(1,-1,1,-1,\dots)\quad(5);$$
--   3. $T_G$ is the Gaussian channel (2) with matrices $X$ and $\Gamma_A+\Gamma_C\Lambda X+(\Gamma_C\Lambda X)^T+X^T\Lambda^T\Gamma_B\Lambda X$;
--   4. on covariance matrices of inputs with finite second moments,
--   $$\gamma\mapsto X^T\gamma X+\big[\Gamma_A+\Gamma_C\Lambda X+(\Gamma_C\Lambda X)^T+X^T\Lambda^T\Gamma_B\Lambda X\big]\quad(4).$$
--
--   Differences from the source:
--   - encoding: N bosonic modes with canonical operators R, density operators and channels on L²(ℝ^N) → Fock-basis arrays on ℓ²(M → ℕ) for a finite mode type M; trace class, density operators and channels (CPTP on trace class, all finite amplifications) from the published Dependency50.P33; W_ξ = e^{iξ·R} as the product of the published Fock displacement matrices (Dependency50.P39); reason: unitarily equivalent model (Hermite functions); no cutoff; the same instances
--   - encoding: d_k = tr[ρR_k], Γ_kl = tr[ρ{R_k − d_k, R_l − d_l}_+], finite second moments → d_k = −i∂_kχ_ρ(0), Γ_kl = −2∂_k∂_lχ_ρ(0) − 2d_kd_l, finite second moments := χ_ρ is C²; reason: χ_ρ(tξ) is the characteristic function of the distribution of ξ·R in ρ; the identities are the standard moment formulas, with the same values
--   - reading: teleportation conventions (beam splitter, which port measures Q or P, sign of the displacement, 'the matrix of displacement transformations √2X') → Bob measures (Q_in + Q_B)/√2 and (P_in − P_B)/√2 (Bell vectors (W_{√2σm} ⊗ 𝟙)Σ(−1)^{|n|}|n⟩|n⟩), Alice shifts her first moments by √2Xᵀm; reason: the text fixes no sign convention; these give Λ = diag(1, −1, …) and χ_in(Xξ) exactly as printed, in the transpose convention of Eq. (2) (planning reading)
--   - encoding: Γ the CM of ω (symmetric by definition) → hypotheses Γᵀ = Γ and χ_ω = exp(−¼ξ·Γξ); reason: a covariance matrix is symmetric; this fixes the blocks Γ_C, Γ_Cᵀ
--   - encoding: input with CM γ in (4) → every input density operator with finite second moments, γ = covMat ρ; reason: a covariance matrix exists exactly for inputs with finite second moments
-- source:
--   M. M. Wolf, D. Pérez-García, G. Giedke, Quantum Capacities of Bosonic Channels, arXiv:quant-ph/0606132v1, Eqs. (4), (5), p. 2

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_43.hex_5e.Def_WolfBosonicCap_PhaseSpace
import Definitions.hex_e0.hex_d7.Def_WolfBosonicCap_Moments
import Definitions.hex_d3.hex_a1.Def_WolfBosonicCap_Composite
import Definitions.hex_73.hex_19.Def_WolfBosonicCap_GaussianChannel
import Definitions.hex_75.hex_71.Def_WolfBosonicCap_Capacity
import Definitions.hex_7a.hex_4f.Def_WolfBosonicCap_Degradable
import Definitions.hex_bc.hex_93.Def_WolfBosonicCap_OneWayDistillation
import Definitions.hex_fc.hex_57.Def_WolfBosonicCap_Teleportation

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClass IsTraceClassChannel)

attribute [local instance] Classical.propDecidable

namespace WolfBosonicCap

/-- Eqs. (4)–(5) (arXiv:quant-ph/0606132v1, p. 2): teleportation through a centered Gaussian state
`ω` of `N_A = N_B` modes with covariance matrix `Γ = (Γ_A Γ_C; Γ_Cᵀ Γ_B)` by the standard protocol
with displacement matrix `√2X` is a channel mapping every input characteristic function to
`χ_out(ξ) = χ_in(Xξ) χ_Γ(ξ ⊕ ΛXξ)`; it is the Gaussian channel with matrices `X` and
`Γ_A + Γ_CΛX + (Γ_CΛX)ᵀ + XᵀΛᵀΓ_BΛX`, acting on covariance matrices as (4). -/
theorem teleportation_channel {M : Type} [Fintype M] (ω : Op (M ⊕ M)) (hω : IsDensity ω)
    (Γ : Matrix (Phase (M ⊕ M)) (Phase (M ⊕ M)) ℝ) (hΓ : Γᵀ = Γ)
    (hχ : ∀ ξ, charFun ω ξ = gaussChar 0 Γ ξ) (X : Matrix (Phase M) (Phase M) ℝ) :
    IsTraceClassChannel (teleportOut ω X) ∧
    (∀ ρ : Op M, IsTraceClass ρ → ∀ ξ : Phase M → ℝ,
      charFun (teleportOut ω X ρ) ξ = charFun ρ (X.mulVec ξ) *
        charFun ω (phaseSum ξ ((lam M).mulVec (X.mulVec ξ)))) ∧
    IsGaussianChannel X (blockA Γ + blockC Γ * lam M * X + (blockC Γ * lam M * X)ᵀ +
      Xᵀ * (lam M)ᵀ * blockB Γ * lam M * X) (teleportOut ω X) ∧
    (∀ ρ : Op M, IsDensity ρ → HasFiniteSecondMoments ρ →
      HasFiniteSecondMoments (teleportOut ω X ρ) ∧
      covMat (teleportOut ω X ρ) = Xᵀ * covMat ρ * X + (blockA Γ + blockC Γ * lam M * X +
        (blockC Γ * lam M * X)ᵀ + Xᵀ * (lam M)ᵀ * blockB Γ * lam M * X)) := by sorry

end WolfBosonicCap
