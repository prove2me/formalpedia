-- Prove2me | Theorems.hex_7b.hex_89.Thm_ModiDiscord_eq_96
-- name    : ModiDiscord.eq_96
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:46:26.689487+00:00
-- url     : https://prove2.me/theorems/7b89a1a8-8dc3-514a-aa00-87d302974938
-- title:
--   Sec. V.B.3, Eq. (96) — $\min_{U}E_D(\tilde\rho_{A:A'})=\min_UE_R(\tilde\rho_{A:A'})=D_R(\rho_A)$
-- statement:
--   For every $n$-qubit state $\rho_A$:
--   $$Q_D(\rho_A)=\min_{\{U_i\}}E_D(\tilde\rho_{A:A'})=\min_{\{U_i\}}E_R(\tilde\rho_{A:A'})=D_R(\rho_A),$$
--   with $\tilde\rho_{A:A'}$ the activated state for local unitaries $\{U_i\}$ and $D_R$ the relative entropy distance to the fully classical states of Eq. (87); the minima are attained by a common choice of local unitaries.
--
--   Differences from the source:
--   - encoding: min over {U_i} → EReal infima ⨅ over local unitaries, plus an attaining U for both E_D and E_R; reason: attainment is part of 'min'
--   - encoding: an n-qubit state ρ_A → n : ℕ arbitrary, register Fin n → Fin 2; reason: n = 0 (the one-point system) is included and the statement holds there; every n ≥ 1 is the source's case
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. V.B.3, Eq. (96), p. 32

import Definitions.hex_68.hex_7b.Def_ModiDiscord_Distillation

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Relative entropy of discord from entanglement activation, Eq. (96)** (Modi et al.,
arXiv:1112.6238v3, Sec. V.B.3, p. 32). For every `n`-qubit state `ρ_A`, with `ρ̃_{A:A'}` the activated
state for local unitaries `{U_i}`: `Q_D(ρ_A) = min_{U_i} E_D(ρ̃_{A:A'}) = min_{U_i} E_R(ρ̃_{A:A'}) =
D_R(ρ_A)`, where `D_R` is the relative entropy distance to the fully classical states of Eq. (87);
the minima are attained by a common choice of local unitaries. -/
theorem eq_96 (n : ℕ) (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    (⨅ (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (_ : ∀ i, U i ∈ Matrix.unitaryGroup (Fin 2) ℂ),
        distillableEnt (activated ρ U)) =
      (⨅ (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (_ : ∀ i, U i ∈ Matrix.unitaryGroup (Fin 2) ℂ),
        relEntEnt (activated ρ U)) ∧
    (⨅ (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (_ : ∀ i, U i ∈ Matrix.unitaryGroup (Fin 2) ℂ),
        relEntEnt (activated ρ U)) = relEntDiscordFC (X := fun _ : Fin n => Fin 2) ρ ∧
    (∃ U : Fin n → Matrix (Fin 2) (Fin 2) ℂ, (∀ i, U i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        distillableEnt (activated ρ U) = relEntDiscordFC (X := fun _ : Fin n => Fin 2) ρ ∧
        relEntEnt (activated ρ U) = relEntDiscordFC (X := fun _ : Fin n => Fin 2) ρ) := by sorry

end ModiDiscord
