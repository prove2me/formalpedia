-- Prove2me | Theorems.hex_59.hex_37.Thm_FactoredSpaceModels_local_to_global
-- name    : FactoredSpaceModels.local_to_global
-- status  : Proved
-- author  : @holgerdell
-- created : 2026-12-08T15:07:52.860051+00:00
-- url     : https://prove2.me/theorems/593716ed-015f-563c-bfa5-82efcdd5786c
-- title:
--   Lemma 6.5 — From local to global conditional independence
-- statement:
--   Let $X,Y,Z$ be random variables in a factored space $\Omega=\prod_{i\in I}\Omega_i$. Let $Q\in\bigtriangleup^{\otimes}(\Omega)$, the set of distributions that factorize over $\Omega$, and let $\epsilon>0$. Write $d$ for the Euclidean distance on this set in $\mathbb R^\Omega$. If $X\mathrel{\perp\!\!\!\perp}^{Q'}Y\mid Z$ holds for all $Q'\in\bigtriangleup^{\otimes}(\Omega)$ with $d(Q,Q')<\epsilon$, then
--   $$
--   X\mathrel{\perp\!\!\!\perp}^{P}Y\mid Z\qquad\text{for all }P\in\bigtriangleup^{\otimes}(\Omega).
--   $$
-- source:
--   https://arxiv.org/html/2412.02579v2#S6.Thmtheorem5

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_73.hex_22.Def_FactoredSpaceModels_FactorizingDistributions

open FactoredSpaceModels

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Ω : FactoredSpaceModels.FactoredSpace I}
variable [∀ i, Fintype (Ω.Factor i)]

theorem FactoredSpaceModels.local_to_global {α β γ : Type*}
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (Q : FactorizingDistribution (Ω := Ω)) (ε : ℝ) (hε : 0 < ε)
    (hLocal : ∀ Q' : FactorizingDistribution (Ω := Ω),
      dist (WithLp.toLp 2 Q.coordinates) (WithLp.toLp 2 Q'.coordinates) < ε →
        CondIndep Q'.pmf X Y Z) :
    ∀ P : FactorizingDistribution (Ω := Ω), CondIndep P.pmf X Y Z := by sorry
