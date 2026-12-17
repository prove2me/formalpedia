-- Prove2me | Theorems.hex_72.hex_5a.Thm_RealQT_proposition_5
-- name    : RealQT.proposition_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:18.410658+00:00
-- url     : https://prove2.me/theorems/725ac011-86ff-5651-a610-d4af2e888fe6
-- title:
--   Proposition 5 — QT models are RNQT models
-- statement:
--   There is a family of injective real-linear maps $M_S,E_S:\mathbb C^{d_S\times d_S}\to\mathbb R^{2^jd_S\times2^jd_S}$, one pair for every group $S$ of $j\ge1$ parties with joint complex space $\mathbb C^{d_S}$, such that
--
--   1. $M_S$ sends QT states to RQT states and $E_S$ sends QT effects to RQT effects, all commuting with $\bar J^{(j)}\otimes\mathbb 1_{d_S}$;
--   2. $\operatorname{Re}\operatorname{tr}[\rho F]=\operatorname{tr}[M_S(\rho)E_S(F)]$ for every QT state $\rho$ and Hermitian $F$;
--   3. for groups $X$ of $j$ and $Y$ of $k$ parties, QT states $\rho_X,\sigma_Y$ and QT effects $X_\alpha,Y_\beta$:
--   $$
--   M_{XY}(\rho_X\otimes_K\sigma_Y)=M_X(\rho_X)\otimes_{\mathrm R}M_Y(\sigma_Y),\qquad E_{XY}(X_\alpha\otimes_KY_\beta)=E_X(X_\alpha)\otimes_{R^*}E_Y(Y_\beta),
--   $$
--   with the RNQT rules $\otimes_{\mathrm R}=2(\cdot\otimes_R\cdot)$ and $\otimes_{R^*}=\otimes_R$.
--
--   QT is thus a sub-theory of RNQT, the real theory with modified composition rules.
--
--   Differences from the source:
--   - reading: maps $(M_X,E_X)$ for any subsets $X$ of the parties $AB\dots$ → a family indexed by the number $j\ge1$ of parties in the group and the group's joint complex space; the composite of $X$ and $Y$ is ordered $X$ first (phase-left layout); reason: the paper's maps on a group depend only on these data, and the factor order of $X\cup Y$ is the paper's $\cong$
--   - reading: $\otimes_R$ (upright, eq. (14a)) → the RNQT state rule $2(\cdot\otimes_R\cdot)$ (eq. (35a)); reason: the PDF's upright and italic R-products are distinct symbols; 'effetcs' is a typo
--   - generalization: an embedding of one $n$-partite model; distributions for effects → one family for all $n$; the Born rule identity for every Hermitian $F$; reason: implies the source's statement for each $n$ and each effect
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 14 (PDF p. 14), Proposition 5, eqs. (14a)–(14b)

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_60.hex_39.Def_RealQT_rprod
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Proposition 5** (QT models are RNQT models, eqs. (14a)–(14b), p. 14). There is a family of
real-linear maps `M_S, E_S : ℂ^{d_S×d_S} → ℝ^{2^{j}d_S×2^{j}d_S}`, one pair for every group `S` of
`j ≥ 1` parties with joint complex space `ℂ^{d_S}`, such that each `M_S, E_S` is injective; `M_S`
sends QT states to RQT states and `E_S` sends QT effects to RQT effects, all of them commuting with
`J̄⁽ʲ⁾ ⊗ 1`; `Re tr[ρF] = tr[M_S(ρ) E_S(F)]` for every state `ρ` and Hermitian `F`; and the
composition rules of QT go to those of RNQT: for groups `X, Y` (of `j` and `k` parties),
`M_{XY}(ρ_X ⊗_K σ_Y) = M_X(ρ_X) ⊗_{R,upright} M_Y(σ_Y)` and
`E_{XY}(X ⊗_K Y) = E_X(X) ⊗_{R*} E_Y(Y)` for states and effects respectively (phase-left layout). -/
theorem proposition_5 :
    ∃ M E : (j : ℕ) → (ι : Type) → Matrix ι ι ℂ →ₗ[ℝ]
        Matrix ((Fin j → Fin 2) × ι) ((Fin j → Fin 2) × ι) ℝ,
      (∀ (j : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι], 1 ≤ j →
        Function.Injective (M j ι) ∧ Function.Injective (E j ι) ∧
        (∀ ρ : Matrix ι ι ℂ, IsDensity ρ → IsDensity (M j ι ρ) ∧
          (Jbar j ⊗ₖ (1 : Matrix ι ι ℝ)) * M j ι ρ = M j ι ρ * (Jbar j ⊗ₖ (1 : Matrix ι ι ℝ))) ∧
        (∀ F : Matrix ι ι ℂ, IsEffect F → IsEffect (E j ι F) ∧
          (Jbar j ⊗ₖ (1 : Matrix ι ι ℝ)) * E j ι F = E j ι F * (Jbar j ⊗ₖ (1 : Matrix ι ι ℝ))) ∧
        (∀ ρ F : Matrix ι ι ℂ, IsDensity ρ → F.IsHermitian →
          (ρ * F).trace.re = (M j ι ρ * E j ι F).trace)) ∧
      (∀ (j k : ℕ) (ιX ιY : Type) [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY],
        1 ≤ j → 1 ≤ k →
        (∀ (ρ : Matrix ιX ιX ℂ) (σ : Matrix ιY ιY ℂ), IsDensity ρ → IsDensity σ →
          M (j + k) (ιX × ιY) (ρ ⊗ₖ σ) = rnqtStateComp (M j ιX ρ) (M k ιY σ)) ∧
        (∀ (F : Matrix ιX ιX ℂ) (G : Matrix ιY ιY ℂ), IsEffect F → IsEffect G →
          E (j + k) (ιX × ιY) (F ⊗ₖ G) = rnqtEffectComp (E j ιX F) (E k ιY G))) := by sorry

end RealQT
