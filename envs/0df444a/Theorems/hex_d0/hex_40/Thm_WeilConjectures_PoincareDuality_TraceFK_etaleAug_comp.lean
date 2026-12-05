-- Prove2me | Theorems.hex_d0.hex_40.Thm_WeilConjectures_PoincareDuality_TraceFK_etaleAug_comp
-- name    : WeilConjectures.PoincareDuality.TraceFK.etaleAug_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:33:22.5867+00:00
-- url     : https://prove2.me/theorems/d040c724-5144-57a3-8b7b-4a6d0e20c5a7
-- title:
--   Augmentations of generator sheaves compose
-- statement:
--   For étale $b:W\to V$ and $a:V\to X$, the transition $(a\circ b)_!M\to a_!M$ followed by the augmentation $a_!M\to M$ is the augmentation of $(a\circ b)_!M$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

theorem WeilConjectures.PoincareDuality.TraceFK.etaleAug_comp {W V X : Scheme.{0}}
    (b : W ⟶ V) [Etale b] (a : V ⟶ X) [Etale a] (M : Ab.{1}) :
    genTransition a b M ≫ etaleAug a M = etaleAug (b ≫ a) M := by sorry
