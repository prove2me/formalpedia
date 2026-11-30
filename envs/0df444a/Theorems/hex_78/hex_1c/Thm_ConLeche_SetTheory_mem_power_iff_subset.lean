-- Prove2me | Theorems.hex_78.hex_1c.Thm_ConLeche_SetTheory_mem_power_iff_subset
-- name    : ConLeche.SetTheory.mem_power_iff_subset
-- status  : Proved
-- author  : @LG
-- created : 2026-11-29T14:22:25.721875+00:00
-- url     : https://prove2.me/theorems/781c7500-f1e7-5dd3-8f14-fa8a154d9490
-- title:
--   Membership in the power set is the subset relation
-- statement:
--   **Membership in the power set is the subset relation.** Fourth lemma of the derived `Subset` section of `ConLeche/SetTheory/Core.lean`: it patches the interface's power-set characterization onto the derived subset notion. The `mem_power` field says $z \inˢ \mathrm{power}\ x \leftrightarrow \forall w,\ w \inˢ z \to w \inˢ x$ — spelled out with a raw $\forall$; the derived `Subset` notation packages exactly that quantifier shape, so the lemma is the reading aid that makes "the members of `power x` are the subsets of `x`" literal: $z \inˢ \mathrm{power}\ x \leftrightarrow z \subseteqˢ x$. This is the form in which Tarski's Axiom A clause 3 ("power sets stay inside") is consumed downstream in `ConLeche/SetTheory/Derive/Universe.lean`.
--
--   Formalized: for any `ConLeche.SetTheory V`, $z \inˢ \mathrm{power}\ x \leftrightarrow z \subseteqˢ x$.
--
--   **Proof sketch.** Verbatim from the source: `mem_power` — the lemma is definitional unfolding: the right-hand side of `mem_power` *is* `SetTheory.Subset z x` after the notations are expanded.
-- source:
--   blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/SetTheory/Core.lean#L154

import Mathlib
import Definitions.hex_ba.hex_24.Def_conleche_set_theory_core

namespace ConLeche.SetTheory

universe u

theorem mem_power_iff_subset {V : Type u} [ConLeche.SetTheory V] {z x : V} :
    z ∈ˢ power x ↔ z ⊆ˢ x := by sorry

end ConLeche.SetTheory
