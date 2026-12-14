-- Prove2me | Theorems.hex_cc.hex_9d.Thm_BeyondKappaQLS_theorem_1
-- name    : BeyondKappaQLS.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:08.480004+00:00
-- url     : https://prove2.me/theorems/cc9d5c92-d4ce-5ca0-9884-b63b0300cc5b
-- title:
--   Theorem 1 (effective condition number: sup = inf, truncation bounds, and the family of upper bounds)
-- statement:
--   Let $A$ be an invertible complex $N\times N$ matrix with $\|A\|\le1$, so its singular values satisfy $0<\kappa^{-1}\le\sigma_j\le1$ for every $\kappa\ge\|A^{-1}\|$. Let $|b\rangle$ be a unit vector, $x=A^{-1}|b\rangle$, $|x\rangle=x/\|x\|$, and $0<\varepsilon<1$. Then:
--   - (56) $\kappa_{\mathrm{eff}}=\sup\{\sigma^{-1}:\sigma>0,\ \|\Pi_{\mathrm{right},[0,\sigma]}|x\rangle\|>\varepsilon\}=\inf\{\sigma^{-1}:\sigma>0,\ \|\Pi_{\mathrm{right},[0,\sigma]}|x\rangle\|\le\varepsilon\}$;
--   - (57) $\|\Pi_{\mathrm{right},[0,\kappa_{\mathrm{eff}}^{-1})}|x\rangle\|\le\varepsilon$ and $\|\Pi_{\mathrm{right},[0,\kappa_{\mathrm{eff}}^{-1}]}|x\rangle\|>\varepsilon$;
--   - (58) for every real $t>0$, $\kappa_{\mathrm{eff}}\le\big(\|(A)^{-t}_{\mathrm{sv}}|x\rangle\|/\varepsilon\big)^{1/t}$;
--   - (59) for every positive integer $t$, $\kappa_{\mathrm{eff}}\le\big(\|A^{-1\dagger}(A^\dagger A)^{-(t-1)/2}|x\rangle\|/\varepsilon\big)^{1/t}$ if $t$ is odd and $\kappa_{\mathrm{eff}}\le\big(\|(A^\dagger A)^{-t/2}|x\rangle\|/\varepsilon\big)^{1/t}$ if $t$ is even;
--   - (60) $\kappa_{\mathrm{eff}}\le\|A^{-1\dagger}|x\rangle\|/\varepsilon$;
--   - (54)-(55), logarithmic choice of $t$: if $\varepsilon<1/e$ and $t=\ln(1/\varepsilon)/\ln\ln(1/\varepsilon)$, then $t>0$, $(1/\varepsilon)^{1/t}=\ln(1/\varepsilon)$ and $\kappa_{\mathrm{eff}}\le\|(A)^{-t}_{\mathrm{sv}}|x\rangle\|^{1/t}\ln(1/\varepsilon)$;
--   - monotonicity: $t\mapsto\|(A)^{-t}_{\mathrm{sv}}|x\rangle\|^{1/t}$ is non-decreasing on $t>0$ and stays $\le\kappa$, while $t\mapsto(1/\varepsilon)^{1/t}$ is strictly decreasing on $t>0$ with limit $1$ as $t\to\infty$.
--
--   Differences from the source:
--   - reading: sup{σ⁻¹ | ‖Π_right,[0,σ]|x⟩‖ > ε} = inf{σ⁻¹ | ‖Π_right,[0,σ]|x⟩‖ ≤ ε} (56), σ unrestricted → σ ranges over σ > 0 in both sets; reason: for σ ≤ 0 the projection is 0 (all σ_j > 0), so with σ ≤ 0 allowed the inf set would contain every σ⁻¹ ≤ 0 and the inf would be −∞; σ⁻¹ presupposes σ ≠ 0
--   - encoding: an invertible square matrix A, vectors |b⟩, x → A : Matrix (Fin N) (Fin N) ℂ, vectors Fin N → ℂ, every N; reason: the paper's finite-dimensional setting; same objects
--   - encoding: singular values 0 < κ⁻¹ ≤ σ_j ≤ 1 → IsUnit A, ‖A‖ ≤ 1 (spectral norm) and κ with ‖A⁻¹‖ ≤ κ; reason: σ_j ≤ 1 iff ‖A‖ ≤ 1 and κ⁻¹ ≤ σ_j for all j iff ‖A⁻¹‖ ≤ κ
--   - encoding: Π_right,S = Σ_{σ_j∈S}|v_j⟩⟨v_j|, Π_left,S = Σ_{σ_j∈S}|u_j⟩⟨u_j| from an SVD → 1_S(√(A†A)), 1_S(√(AA†)) by the Hermitian functional calculus; reason: equal to the paper's sums for every SVD (also with repeated singular values); basis-independent
--   - encoding: (A)^{-t}_sv = Σ_j σ_j^{-t}|u_j⟩⟨v_j| → A^{-1†}·cfc(s ↦ s^{-(t-1)/2})(A†A); reason: equal for invertible A and every real t (A^{-1†} = Σσ_j⁻¹|u_j⟩⟨v_j|, (A†A)^{-(t-1)/2} = Σσ_j^{-(t-1)}|v_j⟩⟨v_j|)
--   - encoding: (A†A)^{-(t−1)/2}, (A†A)^{-t/2} for positive integers t (59) → ((A†A)⁻¹)^((t−1)/2), ((A†A)⁻¹)^(t/2) with natural-number exponents; reason: for odd (resp. even) t the exponent is a natural number; this is the 'standard matrix inversion' of p. 20
--   - reading: t = Θ(log(1/ε)/log log(1/ε)) yields bounds with logarithmic dependence on the inverse accuracy → for ε < 1/e and t = ln(1/ε)/ln ln(1/ε): t > 0, (1/ε)^{1/t} = ln(1/ε) and κ_eff ≤ ‖(A)^{-t}_sv|x⟩‖^{1/t} ln(1/ε); reason: the concrete choice (54)-(55) of p. 20 that the sentence summarizes; ε < 1/e is needed for t > 0
--   - reading: as t increases, ‖(A)^{-t}_sv|x⟩‖^{1/t} increases monotonically below κ while (1/ε)^{1/t} decreases to unity → MonotoneOn (non-decreasing) on t > 0 and ≤ κ for all t > 0; (1/ε)^{1/t} StrictAntiOn t > 0 with limit 1 as t → ∞; reason: Eqs. (48)-(49), p. 20: weighted power means increase with the exponent (the paper does not claim strict increase)
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Theorem 1, p. 21

import Mathlib
import Definitions.hex_30.hex_2e.Def_BeyondKappaQLS_SVD

set_option autoImplicit false

open Matrix

namespace BeyondKappaQLS

/-- **Theorem 1** (effective condition number, arXiv:2607.07691v2, p. 21). Let `A` be an invertible
`N × N` complex matrix with `‖A‖ ≤ 1` (singular values `0 < κ⁻¹ ≤ σ_j ≤ 1` for any `κ ≥ ‖A⁻¹‖`),
`|b⟩` a unit vector, `x = A⁻¹|b⟩`, `|x⟩ = x/‖x‖`, and `0 < ε < 1`. Then
* (56) `κ_eff = sup {σ⁻¹ : σ > 0, ‖Π_right,[0,σ]|x⟩‖ > ε} = inf {σ⁻¹ : σ > 0, ‖Π_right,[0,σ]|x⟩‖ ≤ ε}`;
* (57) `‖Π_right,[0,κ_eff⁻¹)|x⟩‖ ≤ ε` and `‖Π_right,[0,κ_eff⁻¹]|x⟩‖ > ε`;
* (58) `κ_eff ≤ (‖(A)^{-t}_sv|x⟩‖/ε)^{1/t}` for every real `t > 0`;
* (59) for every positive integer `t`: `κ_eff ≤ (‖A^{-1†}(A†A)^{-(t-1)/2}|x⟩‖/ε)^{1/t}` if `t` is
  odd and `κ_eff ≤ (‖(A†A)^{-t/2}|x⟩‖/ε)^{1/t}` if `t` is even;
* (60) `κ_eff ≤ ‖A^{-1†}|x⟩‖/ε`;
* the logarithmic choice (54)-(55): for `ε < 1/e` and `t = ln(1/ε)/ln ln(1/ε)`, `t > 0`,
  `(1/ε)^{1/t} = ln(1/ε)` and `κ_eff ≤ ‖(A)^{-t}_sv|x⟩‖^{1/t} ln(1/ε)`;
* monotonicity: `t ↦ ‖(A)^{-t}_sv|x⟩‖^{1/t}` is non-decreasing on `t > 0` and stays `≤ κ`, while
  `t ↦ (1/ε)^{1/t}` is strictly decreasing on `t > 0` with limit `1` as `t → ∞`. -/
theorem theorem_1 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : IsUnit A) (hA1 : opNorm A ≤ 1)
    (κ : ℝ) (hκ : opNorm A⁻¹ ≤ κ) (b : Fin N → ℂ) (hb : vnorm b = 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let xh := normalize (solution A b)
    let κeff := effCond A b ε
    -- (56)
    κeff = sInf {k : ℝ | ∃ σ : ℝ, 0 < σ ∧ k = σ⁻¹ ∧
      vnorm (svProjRight A (Set.Icc 0 σ) *ᵥ xh) ≤ ε} ∧
    -- (57)
    vnorm (svProjRight A (Set.Ico 0 κeff⁻¹) *ᵥ xh) ≤ ε ∧
    ε < vnorm (svProjRight A (Set.Icc 0 κeff⁻¹) *ᵥ xh) ∧
    -- (58)
    (∀ t : ℝ, 0 < t → κeff ≤ (vnorm (svtInv A t *ᵥ xh) / ε) ^ (1 / t)) ∧
    -- (59)
    (∀ t : ℕ, 0 < t →
      (Odd t → κeff ≤
        (vnorm (((A⁻¹)ᴴ * ((Aᴴ * A)⁻¹) ^ ((t - 1) / 2)) *ᵥ xh) / ε) ^ (1 / (t : ℝ))) ∧
      (Even t → κeff ≤ (vnorm (((Aᴴ * A)⁻¹) ^ (t / 2) *ᵥ xh) / ε) ^ (1 / (t : ℝ)))) ∧
    -- (60)
    κeff ≤ vnorm ((A⁻¹)ᴴ *ᵥ xh) / ε ∧
    -- (54)-(55): t = ln(1/ε) / ln ln(1/ε)
    (ε < Real.exp (-1) →
      0 < Real.log (1 / ε) / Real.log (Real.log (1 / ε)) ∧
      (1 / ε) ^ (1 / (Real.log (1 / ε) / Real.log (Real.log (1 / ε)))) = Real.log (1 / ε) ∧
      κeff ≤ vnorm (svtInv A (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) *ᵥ xh) ^
          (1 / (Real.log (1 / ε) / Real.log (Real.log (1 / ε)))) * Real.log (1 / ε)) ∧
    -- monotonicity in t
    MonotoneOn (fun t : ℝ => vnorm (svtInv A t *ᵥ xh) ^ (1 / t)) (Set.Ioi 0) ∧
    (∀ t : ℝ, 0 < t → vnorm (svtInv A t *ᵥ xh) ^ (1 / t) ≤ κ) ∧
    StrictAntiOn (fun t : ℝ => (1 / ε) ^ (1 / t)) (Set.Ioi 0) ∧
    Filter.Tendsto (fun t : ℝ => (1 / ε) ^ (1 / t)) Filter.atTop (nhds 1) := by sorry

end BeyondKappaQLS
