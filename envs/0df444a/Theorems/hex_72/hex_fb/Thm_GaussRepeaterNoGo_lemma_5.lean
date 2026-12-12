-- Prove2me | Theorems.hex_72.hex_fb.Thm_GaussRepeaterNoGo_lemma_5
-- name    : GaussRepeaterNoGo.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:46:12.863406+00:00
-- url     : https://prove2.me/theorems/72fb7c4e-e685-5f0e-8586-74ffc145d19f
-- title:
--   Lemma 5 — every $1/\gamma$-extendable Gaussian state is $(\mathrm{id}_A\otimes S\circ\mathcal A_\gamma)(\sigma_{AB})$ (corrected: $\gamma>0$)
-- statement:
--   For every $\gamma\in(0,1]$ and every $1/\gamma$-extendable Gaussian state $\rho_{AB}$ (QCM $V$, any first moments $d$, any numbers of modes) there are a Gaussian state $\sigma_{AB}$ (QCM $V^\sigma$, first moments $d^\sigma$) and a Gaussian unitary $S$ on $B$ (symplectic matrix $S$ and displacement $\delta$) such that $\rho_{AB}=\mathrm{id}_A\otimes(S\circ\mathcal A_\gamma)(\sigma_{AB})$, that is $V=(I_A\oplus S)\big[(I_A\oplus\sqrt\gamma I_B)V^\sigma(I_A\oplus\sqrt\gamma I_B)+0_A\oplus(1-\gamma)I_B\big](I_A\oplus S)^T$ and $d=(I_A\oplus S)(I_A\oplus\sqrt\gamma I_B)d^\sigma+(0_A\oplus\delta)$.
--
--   Differences from the source:
--   - correction: every 1/γ-extendable Gaussian state, γ ∈ [0,1] (Definition 2) → γ ∈ (0,1]; reason: false at γ = 0: for one-mode A and B, ρ = thermal ⊗ thermal with V = νI ⊕ νI, ν > 1, satisfies Eq. (1) with γ = 0 and Δ_B = νI, but (S ∘ A_0)(σ) has a pure B marginal (A_0 outputs the vacuum and S is unitary), so ρ_B = thermal is not of that form; the proof divides by √γ and γ (Eq. (3)), so γ > 0 is the intended range
--   - encoding: Gaussian states ρ_AB, σ_AB, the attenuation A_γ and conjugation by a Gaussian unitary S → pairs (d, V) with V a QCM, the QCM/mean action of A_γ on B, and a symplectic matrix S with displacement δ; reason: Gaussian states are determined by their first moments and QCM, and every QCM with any first moments is a Gaussian state (p. 2); Gaussian unitaries act by (S, δ)
-- source:
--   arXiv:2606.05097v2, Lemma 5, p. 3

import Mathlib
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_2e.hex_8b.Def_GaussRepeaterNoGo_PhaseSpace
import Definitions.hex_4a.hex_09.Def_GaussRepeaterNoGo_FracExt

open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance)
open GaussEITomo (IsValidCov IsSymplectic)

namespace GaussRepeaterNoGo

/-- arXiv:2606.05097v2, Lemma 5, p. 3 (corrected: `γ > 0`): every `1/γ`-extendable Gaussian state
`ρ_AB` (QCM `V`, first moments `d`) equals `(id_A ⊗ (S ∘ A_γ))(σ_AB)` for a Gaussian state `σ_AB`
(QCM `Vσ`, first moments `dσ`) and a Gaussian unitary `S` on `B` (symplectic matrix `S`,
displacement `δ`): `V = (I_A ⊕ S)(attenB γ Vσ)(I_A ⊕ S)ᵀ` and
`d = (I_A ⊕ S)(I_A ⊕ √γ I_B) dσ + (0_A ⊕ δ)`. Gaussian states are determined by `(d, V)` with
`V` a QCM, and Gaussian unitaries act by `(S, δ)`. -/
theorem lemma_5 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (γ : ℝ) (hγ : 0 < γ) (V : OscillatorCovariance (A ⊕ B)) (d : (A ⊕ B) × Fin 2 → ℝ)
    (hV : FracExt V γ) :
    ∃ (Vσ : OscillatorCovariance (A ⊕ B)) (dσ : (A ⊕ B) × Fin 2 → ℝ)
      (S : Matrix (B × Fin 2) (B × Fin 2) ℝ) (δ : B × Fin 2 → ℝ),
      IsValidCov Vσ ∧ IsSymplectic S ∧
      V = liftB S * attenB γ Vσ * (liftB S).transpose ∧
      d = (liftB S).mulVec
          ((liftB (Real.sqrt γ • (1 : Matrix (B × Fin 2) (B × Fin 2) ℝ))).mulVec dσ) +
        embedB δ := by sorry

end GaussRepeaterNoGo
