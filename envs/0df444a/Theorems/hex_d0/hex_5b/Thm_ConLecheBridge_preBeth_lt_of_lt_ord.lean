-- Prove2me | Theorems.hex_d0.hex_5b.Thm_ConLecheBridge_preBeth_lt_of_lt_ord
-- name    : ConLecheBridge.preBeth_lt_of_lt_ord
-- status  : Proved
-- author  : @LG
-- created : 2026-11-29T02:22:01.723529+00:00
-- url     : https://prove2.me/theorems/d05b8207-5aef-589c-a449-5d81f702999d
-- title:
--   Below an inaccessible, the beth function stays below it (strong limitness)
-- statement:
--   **Below an inaccessible, the beth function stays below it (strong limitness).** The strong-limit input to the cardinality of $V_\kappa$. Mathlib's `card_vonNeumann` computes $|V_o| = \mathrm{preBeth}\ o$ for every ordinal $o$; for $o = \kappa.\mathrm{ord}$ with $\kappa$ inaccessible the source needs $\mathrm{preBeth}\ a < \kappa$ for all $a < \kappa.\mathrm{ord}$, which is exactly the statement that no iterated power set of a set below $\kappa$ reaches $\kappa$ — "$\mathrm{preBeth}\ o$ is the supremum of $2^{\mathrm{preBeth}\ a}$ for $a < o$" (Mathlib), the pre-beth function.
--
--   Formalized: if $\kappa$ is inaccessible and $a < \kappa.\mathrm{ord}$, then $\mathrm{preBeth}\ a < \kappa$.
--
--   **Proof sketch.** Transfinite induction on $a$ (`Ordinal.limitRecOn`). *Zero:* $\mathrm{preBeth}\ 0 = 0 < \kappa$ (`preBeth_zero`, `IsInaccessible.pos`). *Successor:* $\mathrm{preBeth}\ (a+1) = 2^{\mathrm{preBeth}\ a}$ (`preBeth_add_one`), and $2^{\mathrm{preBeth}\ a} < \kappa$ because $\mathrm{preBeth}\ a < \kappa$ by induction and $\kappa$ is a strong limit (`IsStrongLimit` applied through `IsInaccessible.isStrongLimit`/`isStrongPrelimit`). *Limit:* $\mathrm{preBeth}\ a = \bigsqcup_{b \in Iio\ a} \mathrm{preBeth}\ b$ (`preBeth_limit`), and the supremum of $< \kappa$ many ordinals each $< \kappa$ is $< \kappa$ by regularity — `Cardinal.lift_iSup_lt_of_lt_cof_ord`, with the cofinality hypothesis reached by rewriting $(\mathrm{lift}\ \kappa).\mathrm{isRegular}$ (regularity lifts) and $\mathrm{card}\,(Iio\ a) \le a < \kappa.\mathrm{ord}$ (`Ordinal.cardinalMk_Iio` and $a < \kappa.\mathrm{ord}$; `lift_lift`, `lift_lt`). Both defining properties of inaccessibility — strong limit and regular — are used, in the successor and limit cases respectively.
-- source:
--   blob/4d3983423b57b7aa127118e1677517e5b40b959e/bridge/lean4lean-model/ConLecheBridge/Carneiro.lean#L87-L102

import Mathlib
import Definitions.hex_43.hex_e7.Def_conleche_set_theory
import Definitions.hex_45.hex_37.Def_omega_inaccessibles

namespace ConLecheBridge

universe u

open Cardinal Order ZFSet

theorem preBeth_lt_of_lt_ord {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    ∀ {a : Ordinal.{u}}, a < κ.ord → preBeth a < κ := by sorry

end ConLecheBridge
