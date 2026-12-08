-- Prove2me | Theorems.hex_79.hex_eb.Thm_FactoredSpaceModels_history_union_events_set
-- name    : FactoredSpaceModels.history_union_events_set
-- status  : Proved
-- author  : @holgerdell
-- created : 2026-12-08T14:50:06.597361+00:00
-- url     : https://prove2.me/theorems/79eb124c-139b-5324-8435-41786ff029c8
-- title:
--   Lemma 4.9 — History of an observable from its level sets
-- statement:
--   Let $X$ be a random variable defined on a factored space $\Omega$. For all events $C\subseteq\Omega$, we have
--   $$
--   \mathcal H(X\mid C)=\bigcup_{x\in\mathrm{Val}(X)}\mathcal H(x\mid C),
--   $$
--   where $x$ on the right denotes the event $\{\omega\in\Omega:X(\omega)=x\}$.
-- source:
--   https://arxiv.org/html/2412.02579v2#S4.Thmtheorem9

import Definitions.hex_bc.hex_26.Def_FactoredSpaceModels_Core

open FactoredSpaceModels

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Ω : FactoredSpaceModels.FactoredSpace I}

theorem FactoredSpaceModels.history_union_events_set {α : Type*}
    (X : Ω → α) (C : Set Ω) :
    (ℋ X C : Set I) = ⋃ x, (ℋₑ {ω | X ω = x} C : Set I) := by sorry
