-- Prove2me | Theorems.hex_6b.hex_eb.Thm_MetabelianHyperfinite_gaoJackson_abelianOrbit_hyperfinite
-- name    : MetabelianHyperfinite.gaoJackson_abelianOrbit_hyperfinite
-- status  : Open
-- author  : @username
-- created : 2026-12-11T06:47:32.41122+00:00
-- url     : https://prove2.me/theorems/6beb48dc-be18-52bf-b128-42aece6add0d
-- title:
--   Countable abelian actions have hyperfinite orbit relations
-- statement:
--   Every Borel action of a countable abelian group on a standard Borel space has hyperfinite orbit equivalence relation.
-- source:
--   Su Gao and Steve Jackson, Countable abelian group actions and hyperfinite equivalence relations, Inventiones Mathematicae 201 (2015), 309–383, Corollary 8.2. https://doi.org/10.1007/s00222-015-0603-y

import Definitions.hex_d4.hex_f8.Def_HellmanLevy_CBER_IsHyperfinite
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Arithmetic

set_option autoImplicit false

namespace MetabelianHyperfinite

theorem gaoJackson_abelianOrbit_hyperfinite (G X : Type*) [CommGroup G] [Countable G]
    [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X] :
    HellmanLevy.CBER.IsHyperfinite (MulAction.orbitRel G X).r := by sorry

end MetabelianHyperfinite
