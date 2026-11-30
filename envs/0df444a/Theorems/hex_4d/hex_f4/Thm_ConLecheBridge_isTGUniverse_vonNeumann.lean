-- Prove2me | Theorems.hex_4d.hex_f4.Thm_ConLecheBridge_isTGUniverse_vonNeumann
-- name    : ConLecheBridge.isTGUniverse_vonNeumann
-- status  : Proved
-- author  : @LG
-- created : 2026-11-29T02:49:14.523587+00:00
-- url     : https://prove2.me/theorems/4df4c1a6-b73f-554f-9d90-a23dd0743ad1
-- title:
--   V_κ is a Grothendieck universe in Tarski's form, for κ inaccessible
-- statement:
--   **$V_\kappa$ is a Grothendieck universe in Tarski's form, for $\kappa$ inaccessible.** The heart of the bridge — the theorem the source's docstring calls the work: "**`V_ κ` is a Grothendieck universe in Tarski's form** (ConLeche's `IsTGUniverse`) for every inaccessible `κ`". ConLeche's `IsTGUniverse` demands the four clauses of Tarski's Axiom A with transitivity; the von Neumann hierarchy stage $V_{\kappa.\mathrm{ord}}$ satisfies them exactly when $\kappa$ is inaccessible.
--
--   Formalized: for $\kappa$ inaccessible, `ConLeche.IsTGUniverse (· ∈ ·) (V_ κ.ord)` — i.e. with Mathlib's membership on `ZFSet`:
--   1. *transitivity*: $y \in V_{\kappa.\mathrm{ord}}$, $z \in y$ $\Rightarrow$ $z \in V_{\kappa.\mathrm{ord}}$;
--   2. *subsets of members are members*: $y \in V_{\kappa.\mathrm{ord}}$, $z \subseteq y$ $\Rightarrow$ $z \in V_{\kappa.\mathrm{ord}}$;
--   3. *power sets stay inside*: $y \in V_{\kappa.\mathrm{ord}}$ $\Rightarrow$ $\exists\ p \in V_{\kappa.\mathrm{ord}},\ \forall z \subseteq y,\ z \in p$;
--   4. *Tarski's clause*: every $y \subseteq V_{\kappa.\mathrm{ord}}$ is equinumerous with $V_{\kappa.\mathrm{ord}}$ or a member of it.
--
--   **Proof sketch.** Clauses 1–2 are Mathlib's general facts about the hierarchy: `isTransitive_vonNeumann` and `mem_vonNeumann_of_subset` — no inaccessibility needed. Clause 3: witness $p := \mathrm{powerset}\ y$; then $\mathrm{rank}\ (\mathrm{powerset}\ y) = \mathrm{succ}\ (\mathrm{rank}\ y)$ (`rank_powerset`), and since $\mathrm{rank}\ y < \kappa.\mathrm{ord}$ with $\kappa.\mathrm{ord}$ a successor limit (`isSuccLimit_ord` from $\aleph_0 \le \kappa$), $\mathrm{succ}\,(\mathrm{rank}\ y) < \kappa.\mathrm{ord}$ (`IsSuccLimit.succ_lt`) — so $p$ is a member containing all subsets (`mem_vonNeumann`, `mem_powerset`). Clause 4: case on $\mathrm{rank}\ y < \kappa.\mathrm{ord}$ — if so, $y$ is a member (`mem_vonNeumann.mpr`); if not, the milestone-4 lemma `card_eq_of_not_rank_lt` gives $\mathrm{card}\ y = \mathrm{card}\ (V_{\kappa.\mathrm{ord}})$, and the milestone-5 lemma `equinumerous_of_card_eq` produces ConLeche's `Equinumerous (· ∈ ·) y (V_ κ.ord)`. This is the point where "a subset `y` of `V_ κ` has rank `≤ κ`; if `< κ` it is a member; otherwise ... $|y| = |V_\kappa|$" (module docstring) becomes the disjunction Tarski's clause asks for.
-- source:
--   blob/4d3983423b57b7aa127118e1677517e5b40b959e/bridge/lean4lean-model/ConLecheBridge/Carneiro.lean#L136-L162

import Mathlib
import Definitions.hex_43.hex_e7.Def_conleche_set_theory
import Definitions.hex_45.hex_37.Def_omega_inaccessibles

namespace ConLecheBridge

universe u

open Cardinal Order ZFSet

theorem isTGUniverse_vonNeumann {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    ConLeche.IsTGUniverse (· ∈ ·) (V_ κ.ord) := by sorry

end ConLecheBridge
