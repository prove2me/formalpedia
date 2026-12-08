-- Prove2me | Theorems.hex_da.hex_06.Thm_FactoredSpaceModels_soundness_completeness
-- name    : FactoredSpaceModels.soundness_completeness
-- status  : Proved
-- author  : @holgerdell
-- created : 2026-12-08T15:06:26.855918+00:00
-- url     : https://prove2.me/theorems/da063fc5-7936-50ce-9fcd-85df4f87bd5f
-- title:
--   Theorem 6.2 — Soundness and completeness of structural independence
-- statement:
--   Let $X,Y,Z$ be random variables on a factored space $\Omega=\prod_{i\in I}\Omega_i$. Then the following statements are equivalent.
--
--   1. $X$ and $Y$ are structurally independent given $Z$ in $\Omega$.
--   2. $X\mathrel{\perp\!\!\!\perp}^{P}Y\mid Z$ holds for all probability distributions $P$ that factorize over $\Omega$.
-- source:
--   https://arxiv.org/html/2412.02579v2#S6.Thmtheorem2

import Definitions.hex_ef.hex_d0.Def_FactoredSpaceModels_Probability

open FactoredSpaceModels

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Ω : FactoredSpaceModels.FactoredSpace I}
variable [∀ i, Fintype (Ω.Factor i)]

theorem FactoredSpaceModels.soundness_completeness {α β γ : Type*}
    (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) :
    StructIndep X Y Z ↔
    ∀ P : PMF Ω, Factorizes P → CondIndep P X Y Z := by sorry
