-- Prove2me | Theorems.hex_99.hex_e2.Thm_SphereOddDegree_projMonodromyPerm_map_eq_permCongr
-- name    : SphereOddDegree.projMonodromyPerm_map_eq_permCongr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:09:28.838861+00:00
-- url     : https://prove2.me/theorems/99e2ccc2-9079-430a-9412-2e81b0c90777
-- title:
--   Sphere Odd Degree: proj Monodromy Perm map eq perm Congr
-- statement:
--   The descended-loop monodromy permutation is the conjugate of the base-loop
--   monodromy permutation by the fibre equivalence of the odd map: for a loop `γ` at
--   `x`,
--   `projMonodromyPerm (γ.map fbar) = (fibreEquiv).permCongr (projMonodromyPerm γ)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean#L313-L324
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean#L313-L324

import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
set_option autoImplicit true
set_option linter.style.haveILetI false
noncomputable section
open SphereOddDegree
open CategoryTheory

theorem SphereOddDegree.projMonodromyPerm_map_eq_permCongr (n : ℕ) (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    {x : RP n} (γ : Path.Homotopic.Quotient x x) :
    projMonodromyPerm n (γ.map ⟨inducedOnRP f hf, (inducedOnRP f hf).continuous⟩)
      = (inducedOnRPFiberEquiv n f hf x).permCongr (projMonodromyPerm n γ) := by sorry
