-- Prove2me | Theorems.hex_a2.hex_c7.Thm_FactoredSpaceModels_strong_completeness_of_isOpen
-- name    : FactoredSpaceModels.strong_completeness_of_isOpen
-- status  : Proved
-- author  : @holgerdell
-- created : 2026-12-08T15:08:03.439858+00:00
-- url     : https://prove2.me/theorems/a2c7a40e-a441-5faa-afbc-79eeb71989af
-- title:
--   Proposition 6.6 — Strong completeness
-- statement:
--   Let $X,Y,Z$ be random variables in a factored space $\Omega$. Write $\bigtriangleup^{\otimes}(\Omega)$ for the distributions that factorize over $\Omega$, with the topology inherited from $\mathbb R^\Omega$. If there exists a nonempty open set $S\subseteq\bigtriangleup^{\otimes}(\Omega)$ with $X\mathrel{\perp\!\!\!\perp}^{P}Y\mid Z$ for all $P\in S$, then
--   $$
--   X\mathrel{\perp}^{\Omega}Y\mid Z.
--   $$
-- source:
--   https://arxiv.org/html/2412.02579v2#S6.Thmtheorem6

import Definitions.hex_73.hex_22.Def_FactoredSpaceModels_FactorizingDistributions

open FactoredSpaceModels

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Ω : FactoredSpaceModels.FactoredSpace I}
variable [∀ i, Fintype (Ω.Factor i)]

theorem FactoredSpaceModels.strong_completeness_of_isOpen {α β γ : Type*}
    (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ)
    (h : ∃ S : Set (FactorizingDistribution (Ω := Ω)), S.Nonempty ∧ IsOpen S ∧
      ∀ P ∈ S, CondIndep P.pmf X Y Z) : StructIndep X Y Z := by sorry
