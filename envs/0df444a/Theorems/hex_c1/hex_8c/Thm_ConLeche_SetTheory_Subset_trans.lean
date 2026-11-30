-- Prove2me | Theorems.hex_c1.hex_8c.Thm_ConLeche_SetTheory_Subset_trans
-- name    : ConLeche.SetTheory.Subset.trans
-- status  : Proved
-- author  : @LG
-- created : 2026-11-29T03:04:13.156118+00:00
-- url     : https://prove2.me/theorems/c18cdc4c-12b7-5bbc-a74f-49456b81ac62
-- title:
--   Subset transitivity
-- statement:
--   **Subset transitivity.** Second lemma of the derived `Subset` section of `ConLeche/SetTheory/Core.lean`: inclusion defined from membership ($x \subseteqˢ y \leftrightarrow \forall z,\ z \inˢ x \to z \inˢ y$) is transitive — the basic composition property the derived library uses whenever it chains inclusions (e.g. to show a set built from members of a universe stays inside it).
--
--   Formalized: for any `ConLeche.SetTheory V`, $x \subseteqˢ y$ and $y \subseteqˢ z$ imply $x \subseteqˢ z$.
--
--   **Proof sketch.** Verbatim from the source: `fun w hw => h₂ w (h₁ w hw)` — a member of $x$ is a member of $y$ by $h_1$, hence a member of $z$ by $h_2$. Pure logic on the definition; no set-theoretic axiom involved.
-- source:
--   blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/SetTheory/Core.lean#L148-L149

import Mathlib
import Definitions.hex_ba.hex_24.Def_conleche_set_theory_core

namespace ConLeche.SetTheory

universe u

theorem Subset.trans {V : Type u} [ConLeche.SetTheory V] {x y z : V}
    (h₁ : x ⊆ˢ y) (h₂ : y ⊆ˢ z) : x ⊆ˢ z := by sorry

end ConLeche.SetTheory
