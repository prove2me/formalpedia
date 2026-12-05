-- Prove2me | Theorems.hex_86.hex_fe.Thm_WeilConjectures_PoincareDuality_TraceFK_normalizedRelativePull_augmentation
-- name    : WeilConjectures.PoincareDuality.TraceFK.normalizedRelativePull_augmentation
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T06:40:12.5587+00:00
-- url     : https://prove2.me/theorems/86fee62f-be21-5c5a-a949-429752700cdc
-- title:
--   The relative pullback and augmentations
-- statement:
--   Here $j:U\to P$, $j':U\to Q$ are open immersions and $r:P\to Q$ a refinement with $j'=j\circ r$ (pullback square), over $p:Q\to Y$. `normalizedRelativePull` commutes with the augmentations to the sheaf.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_32.hex_11.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeAugmentation

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
local notation "PB" => smallEtalePullback
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.normalizedRelativePull_augmentation {U P Q Y : Scheme.{0}} (j : U ⟶ P)
    (j' : U ⟶ Q) [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) (A : Ab.{1}) :
    normalizedRelativePull j j' h p A ≫ constSupportAug j A =
      (PB r).map (constSupportAug j' A) ≫ (constIso r A).hom := by sorry
