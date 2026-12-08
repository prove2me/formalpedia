-- Prove2me | Theorems.hex_af.hex_19.Thm_FactoredSpaceModels_completeness_events
-- name    : FactoredSpaceModels.completeness_events
-- status  : Proved
-- author  : @holgerdell
-- created : 2026-12-08T15:03:59.156308+00:00
-- url     : https://prove2.me/theorems/af19f77e-9e35-5e62-87a1-6f17dd11eb76
-- title:
--   Lemma 6.4 — Completeness for events
-- statement:
--   Let $A,B,C\subseteq\Omega$ be events in a factored space $\Omega=\prod_{i\in I}\Omega_i$. Write $\bigtriangleup^{\otimes}(\Omega)$ for the distributions that factorize over $\Omega$. If $A\mathrel{\perp\!\!\!\perp}^{P}B\mid C$ holds for all $P\in\bigtriangleup^{\otimes}(\Omega)$, then the histories satisfy
--   $$
--   \mathcal H(A\mid C)\cap\mathcal H(B\mid C)=\varnothing.
--   $$
-- source:
--   https://arxiv.org/html/2412.02579v2#S6.Thmtheorem4

import Definitions.hex_ef.hex_d0.Def_FactoredSpaceModels_Probability

open FactoredSpaceModels

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Ω : FactoredSpaceModels.FactoredSpace I}
variable [∀ i, Fintype (Ω.Factor i)]

theorem FactoredSpaceModels.completeness_events (A B C : Set Ω)
    (h : ∀ P : PMF Ω, Factorizes P → CondIndepEvents P A B C) :
    ℋₑ A C ∩ ℋₑ B C = ∅ := by sorry
