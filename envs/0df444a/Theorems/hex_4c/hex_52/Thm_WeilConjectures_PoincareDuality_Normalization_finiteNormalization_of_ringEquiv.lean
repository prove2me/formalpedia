-- Prove2me | Theorems.hex_4c.hex_52.Thm_WeilConjectures_PoincareDuality_Normalization_finiteNormalization_of_ringEquiv
-- name    : WeilConjectures.PoincareDuality.Normalization.finiteNormalization_of_ringEquiv
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:51:58.61881+00:00
-- url     : https://prove2.me/theorems/4c524700-06c3-585e-9987-4dd30b69969b
-- title:
--   Finite normalization is invariant under ring isomorphism
-- statement:
--   If $B\simeq B'$ are domains and $B'$ has finite normalization, so does $B$.
-- source:
--   Auxiliary lemma of this formalization (normalization, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5a.hex_67.Def_WeilConjectures_PoincareDuality_AcycLocalNormalization

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.Normalization
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.PoincareDuality.Normalization.finiteNormalization_of_ringEquiv {B B' : Type} [CommRing B] [IsDomain B] [CommRing B']
    [IsDomain B'] (e : B ≃+* B') (h : FiniteNormalization B') : FiniteNormalization B := by sorry
