-- Prove2me | Theorems.hex_77.hex_e0.Thm_ConLecheBridge_card_eq_of_not_rank_lt
-- name    : ConLecheBridge.card_eq_of_not_rank_lt
-- status  : Proved
-- author  : @LG
-- created : 2026-11-29T02:36:26.273949+00:00
-- url     : https://prove2.me/theorems/77e0dfc4-eff7-54ce-ac8a-11a8af9e1951
-- title:
--   A subset of V_κ that is not a member has the cardinality of V_κ
-- statement:
--   **A subset of $V_\kappa$ that is not a member has the cardinality of $V_\kappa$.** The second half of the dichotomy at the heart of Tarski's inaccessibility clause. Mathlib's `mem_vonNeumann` says $y \in V_o \leftrightarrow \mathrm{rank}\ y < o$; so a subset $y \subseteq V_{\kappa.\mathrm{ord}}$ is either a member of $V_{\kappa.\mathrm{ord}}$ (rank $< \kappa.\mathrm{ord}$) or has rank $\ge \kappa.\mathrm{ord}$ — but since $\mathrm{rank}\ y \le \kappa.\mathrm{ord}$ for $y \subseteq V_{\kappa.\mathrm{ord}}$, its rank is then exactly cofinal in $\kappa.\mathrm{ord}$, and regularity forces $\mathrm{card}\ y \ge \kappa = |V_{\kappa.\mathrm{ord}}|$. Combined with $\mathrm{card}\ y \le |V_{\kappa.\mathrm{ord}}|$ (monotonicity), this is the source's "$|y| \ge \kappa$, and since $|V_\kappa| = \beth_\kappa = \kappa$ by **strong limitness**, $|y| = |V_\kappa|$" (module docstring).
--
--   Formalized: if $\kappa$ is inaccessible, $y \subseteq V_{\kappa.\mathrm{ord}}$, and $\neg\,\mathrm{rank}\ y < \kappa.\mathrm{ord}$, then $\mathrm{card}\ y = \mathrm{card}\ (V_{\kappa.\mathrm{ord}})$.
--
--   **Proof sketch.** Two antisymmetry inclusions. ($\le$) `card_mono` from $y \subseteq V_{\kappa.\mathrm{ord}}$. ($\ge$) Rewrite $\mathrm{card}\ (V_{\kappa.\mathrm{ord}}) = \kappa$ by the milestone-3 lemma `card_vonNeumann_ord`; then $\kappa \le \mathrm{card}\ y$ is the contrapositive of the milestone-1 lemma `rank_lt_ord_of_card_lt` (a subset of cardinality $< \kappa$ would have rank $< \kappa.\mathrm{ord}$), applied through `not_lt`. The lemma is exactly the bridge from "rank argument" to "cardinality argument" — the form in which Tarski's clause 4 consumes it.
-- source:
--   blob/4d3983423b57b7aa127118e1677517e5b40b959e/bridge/lean4lean-model/ConLecheBridge/Carneiro.lean#L109-L118

import Mathlib
import Definitions.hex_43.hex_e7.Def_conleche_set_theory
import Definitions.hex_45.hex_37.Def_omega_inaccessibles

namespace ConLecheBridge

universe u

open Cardinal Order ZFSet

theorem card_eq_of_not_rank_lt {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) {y : ZFSet.{u}}
    (hy : y ⊆ V_ κ.ord) (hr : ¬ y.rank < κ.ord) : card y = card (V_ κ.ord) := by sorry

end ConLecheBridge
