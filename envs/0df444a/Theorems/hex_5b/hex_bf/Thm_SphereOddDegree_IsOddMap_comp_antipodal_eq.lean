-- Prove2me | Theorems.hex_5b.hex_bf.Thm_SphereOddDegree_IsOddMap_comp_antipodal_eq
-- name    : SphereOddDegree.IsOddMap.comp_antipodal_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:22.206948+00:00
-- url     : https://prove2.me/theorems/5bbf6e2a-5734-4797-bf96-a6f526f983ed
-- title:
--   Is Odd Map: comp antipodal eq
-- statement:
--   Forward direction of `isOddMap_iff_comp_antipodal`, packaged for dot
--   notation: an odd map commutes with the bundled antipodal map. Using
--   `hf.comp_antipodal_eq` is more convenient than
--   `isOddMap_iff_comp_antipodal.mp hf` at use sites.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L160-L163
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L160-L163

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.IsOddMap.comp_antipodal_eq
    {n : ℕ} {f : C(Sphere n, Sphere n)} (hf : IsOddMap f) :
    f.comp (antipodal n) = (antipodal n).comp f := by sorry
