-- Prove2me | Theorems.hex_83.hex_07.Thm_FactoredSpaceModels_soundness_events
-- name    : FactoredSpaceModels.soundness_events
-- status  : Proved
-- author  : @holgerdell
-- created : 2026-12-08T14:54:28.683493+00:00
-- url     : https://prove2.me/theorems/830779cc-dd35-51fd-a9be-080e78323ad7
-- title:
--   Lemma 6.3 — Soundness for events
-- statement:
--   Let $A,B,C\subseteq\Omega$ be events in a factored space $\Omega=\prod_{i\in I}\Omega_i$. Write $\bigtriangleup^{\otimes}(\Omega)$ for the distributions that factorize over $\Omega$. If the histories satisfy
--   $$
--   \mathcal H(A\mid C)\cap\mathcal H(B\mid C)=\varnothing,
--   $$
--   then $A\mathrel{\perp\!\!\!\perp}^{P}B\mid C$ holds for all $P\in\bigtriangleup^{\otimes}(\Omega)$.
-- source:
--   https://arxiv.org/html/2412.02579v2#S6.Thmtheorem3

import Definitions.hex_ef.hex_d0.Def_FactoredSpaceModels_Probability

open FactoredSpaceModels

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Ω : FactoredSpaceModels.FactoredSpace I}
variable [∀ i, Fintype (Ω.Factor i)]

theorem FactoredSpaceModels.soundness_events (A B C : Set Ω)
    (h : ℋₑ A C ∩ ℋₑ B C = ∅) :
    ∀ P : PMF Ω, Factorizes P → CondIndepEvents P A B C := by sorry
