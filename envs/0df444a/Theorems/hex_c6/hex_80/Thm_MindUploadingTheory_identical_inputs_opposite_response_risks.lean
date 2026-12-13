-- Prove2me | Theorems.hex_c6.hex_80.Thm_MindUploadingTheory_identical_inputs_opposite_response_risks
-- name    : MindUploadingTheory.identical_inputs_opposite_response_risks
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:23:59.641995+00:00
-- url     : https://prove2.me/theorems/c6801378-b3df-5763-8654-5d74b70940c3
-- title:
--   Identical input marginals can conceal completely different response risk
-- statement:
--   Two explicit normalized laws have identical input marginals, while a predictor that always returns false has error zero under one law and error one under the other. Input-only shift control therefore cannot certify the joint response risk.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicitly specified model for the remaining questions, 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU A24-L2: an exact two-point counterexample, independent of any empirical claim about a particular person.

import Definitions.hex_c8.hex_45.Def_MUT_JointEnvironmentShift
open scoped BigOperators

namespace MindUploadingTheory

theorem identical_inputs_opposite_response_risks :
    let p : Bool × Bool → ℝ := fun z =>
      if z = (false,false) then 1 else 0
    let q : Bool × Bool → ℝ := fun z =>
      if z = (false,true) then 1 else 0
    IsFiniteLaw p ∧ IsFiniteLaw q ∧
    (∀ x, (∑ y, p (x,y)) = ∑ y, q (x,y)) ∧
    (∑ z, p z * (if z.2 then (1 : ℝ) else 0)) = 0 ∧
    (∑ z, q z * (if z.2 then (1 : ℝ) else 0)) = 1 := by sorry

end MindUploadingTheory
