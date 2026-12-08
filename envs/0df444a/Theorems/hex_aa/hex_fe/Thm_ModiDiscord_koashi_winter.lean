-- Prove2me | Theorems.hex_aa.hex_fe.Thm_ModiDiscord_koashi_winter
-- name    : ModiDiscord.koashi_winter
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:48:00.891152+00:00
-- url     : https://prove2.me/theorems/aafe8689-c262-565f-88f4-3ed7a6b1ad5f
-- title:
--   Sec. III.D.2, Eq. (60) — Koashi-Winter relation $E_F(B:C)+J(B|A)=S(B)$ for pure $|\psi_{ABC}\rangle$, and $\min_{E_a}S(B|\{E_a\})=E_F(B:C)$
-- statement:
--   For every pure state $|\psi_{ABC}\rangle$ of finite-dimensional systems,
--   $$E_F(B:C)+J(B|A)=S(B),$$
--   equivalently $\min_{\{E_a\}}S(B|\{E_a\})=E_F(B:C)$, the minimum over all finite-outcome POVMs on $A$ being attained. $J(B|A)$ is the supremum over all finite-outcome POVMs on $A$ (Eq. (5)) and $E_F(B:C)=\min\sum_kp_kS(\mathrm{tr}_C\varphi_k)$ over the pure-state ensembles of $\rho_{BC}$ (Eq. (61)).
--
--   Differences from the source:
--   - encoding: E_F(B:C) ≡ min over {p_a, |φ_{BC|a}⟩} → published MadhokDiscord.EoF: infimum over finite pure-state decompositions with any number of members; reason: finite decompositions suffice in finite dimension; the infimum of the defined quantity is its minimum
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. III.D.2, Eq. (60) (Koashi-Winter relation), p. 19

import Definitions.hex_b3.hex_93.Def_ModiDiscord_Tripartite

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Koashi-Winter relation** (Modi et al., arXiv:1112.6238v3, Sec. III.D.2, Eqs. (60)-(61),
p. 19). For every pure state `|ψ_ABC⟩` of finite-dimensional systems,
`E_F(B:C) + J(B|A) = S(B)`, equivalently `min_{E_a} S(B|{E_a}) = E_F(B:C)`, where `J(B|A)` and the
minimum range over all finite-outcome POVMs on `A` (the minimum is attained), and `E_F` is the entanglement of formation of
`ρ_BC` (infimum over finite pure-state decompositions). -/
theorem koashi_winter {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (ψ : EuclideanSpace ℂ ((A × B) × C)) (hψ : ‖ψ‖ = 1) :
    MadhokDiscord.EoF (rhoBC ψ) + classicalCorr (rhoAB ψ) =
        QAlgorithms.vnEntropy (QAlgorithms.traceLeft (rhoAB ψ)) ∧
    sInf {x : ℝ | ∃ (n : ℕ) (E : Fin n → Matrix A A ℂ), QAlgorithms.IsPOVM E ∧
        x = measCondEntropy (rhoAB ψ) E} = MadhokDiscord.EoF (rhoBC ψ) ∧
    ∃ (n : ℕ) (E : Fin n → Matrix A A ℂ), QAlgorithms.IsPOVM E ∧
        measCondEntropy (rhoAB ψ) E = MadhokDiscord.EoF (rhoBC ψ) := by sorry

end ModiDiscord
