-- Prove2me | Theorems.hex_a6.hex_52.Thm_Section4_RealForms_FiniteDetermination_exists_initial_coefficient_test_levelOne
-- name    : Section4.RealForms.FiniteDetermination.exists_initial_coefficient_test_levelOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:53:51.366512+00:00
-- url     : https://prove2.me/theorems/a652fcc6-b213-5687-aabb-e93be417be31
-- title:
--   Finite Determination: exists initial coefficient test level One
-- statement:
--   Initial-segment form of the coefficient test.  The upper endpoint is inclusive and only
--   positive indices are assumed; coefficient zero is automatic from normalization.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L264-L292
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L264-L292

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination

theorem Section4.RealForms.FiniteDetermination.exists_initial_coefficient_test_levelOne (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    ∃ N : ℕ, ∀ f : NormalizedRealModularForm (k : ℤ),
      ((∀ n, 1 ≤ n → n ≤ N → 0 ≤ NormalizedRealModularForm.coeff f n) ↔
        ∀ n, 0 ≤ NormalizedRealModularForm.coeff f n) := by sorry
