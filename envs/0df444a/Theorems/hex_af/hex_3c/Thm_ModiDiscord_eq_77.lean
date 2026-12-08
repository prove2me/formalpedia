-- Prove2me | Theorems.hex_af.hex_3c.Thm_ModiDiscord_eq_77
-- name    : ModiDiscord.eq_77
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:32:39.066246+00:00
-- url     : https://prove2.me/theorems/af3c1ff6-4a7e-54d5-bfd6-5c3863420d51
-- title:
--   Sec. IV.C.1, Eq. (77) — $D(B|A)=0\Rightarrow[\rho_A\otimes1,\rho_{AB}]=0$; the state $\mu|0+\rangle\langle0+|+(1-\mu)|11\rangle\langle11|$; Bell states show the condition is not sufficient
-- statement:
--   (i) For every finite-dimensional state, $D(B|A)=0$ implies $[\rho_A\otimes1_B,\rho_{AB}]=0$ (Eq. (77)).
--   (ii) For $\rho_{AB}=\mu|0+\rangle\langle0+|+(1-\mu)|11\rangle\langle11|$ with $0<\mu<1$: $D(B|A)=0$, $D(A|B)\ne0$ (measurement on $B$) and $[1_A\otimes\rho_B,\rho_{AB}]\ne0$.
--   (iii) Every Bell state commutes with its marginals, $[\rho_A\otimes1,\rho]=[1\otimes\rho_B,\rho]=0$, and has $D(B|A)>0$; so Eq. (77) is necessary but not sufficient.
--
--   Differences from the source:
--   - reading: 'if we take any Bell state' → all four Bell states MadhokDiscord.bellVec k, k = 0,…,3; reason: the page's claim is for any Bell state
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. IV.C.1, Eq. (77), p. 27

import Definitions.hex_0f.hex_3f.Def_ModiDiscord_Examples

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **A necessary condition for zero discord, Eq. (77)** (Modi et al., arXiv:1112.6238v3,
Sec. IV.C.1, p. 27). (i) For every finite-dimensional state, `D(B|A) = 0` implies
`[ρ_A ⊗ 1_B, ρ_AB] = 0`. (ii) For `ρ_AB = μ |0+⟩⟨0+| + (1 − μ)|11⟩⟨11|`, `0 < μ < 1`:
`D(B|A) = 0`, `D(A|B) ≠ 0` (measurement on `B`), and `[1_A ⊗ ρ_B, ρ_AB] ≠ 0`. (iii) Every Bell state
commutes with its marginals (`[ρ_A ⊗ 1, ρ] = [1 ⊗ ρ_B, ρ] = 0`) and has `D(B|A) > 0`; so the
condition is necessary but not sufficient. -/
theorem eq_77 :
    (∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
        (ρ : Matrix (A × B) (A × B) ℂ), QAlgorithms.IsDensityMatrix ρ → discord ρ = 0 →
        Commute (QAlgorithms.traceRight ρ ⊗ₖ (1 : Matrix B B ℂ)) ρ) ∧
    (∀ μ : ℝ, 0 < μ → μ < 1 →
        discord (eq77State μ) = 0 ∧ MadhokDiscord.discord (eq77State μ) ≠ 0 ∧
        ¬ Commute ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ QAlgorithms.traceLeft (eq77State μ))
          (eq77State μ)) ∧
    (∀ k : Fin 4,
        Commute (QAlgorithms.traceRight (Matrix.vecMulVec (MadhokDiscord.bellVec k)
            (star (MadhokDiscord.bellVec k))) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (Matrix.vecMulVec (MadhokDiscord.bellVec k) (star (MadhokDiscord.bellVec k))) ∧
        Commute ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ QAlgorithms.traceLeft
            (Matrix.vecMulVec (MadhokDiscord.bellVec k) (star (MadhokDiscord.bellVec k))))
          (Matrix.vecMulVec (MadhokDiscord.bellVec k) (star (MadhokDiscord.bellVec k))) ∧
        0 < discord (Matrix.vecMulVec (MadhokDiscord.bellVec k)
          (star (MadhokDiscord.bellVec k)))) := by sorry

end ModiDiscord
