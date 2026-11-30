-- Prove2me | Theorems.hex_8f.hex_0e.Thm_ReciprocityTheory_PGsh_Up_U3_v_gamma
-- name    : ReciprocityTheory.PGsh.Up.U3.v_gamma
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T11:06:09.303065+00:00
-- url     : https://prove2.me/theorems/8f0eb9bb-8a85-58de-bc19-ca1f005d23af
-- title:
--   U3: v gamma
-- statement:
--   The U3 construction uses the v gamma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/FourierMapSmulLambdaWeight.lean#L49-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/FourierMapSmulLambdaWeight.lean#L49-L120

import Definitions.hex_26.hex_54.Def_ReciprocityTheory_DualLattices_SumLambdaWeight
import Definitions.hex_b0.hex_0c.Def_ReciprocityTheory_DualLattices_FourierMapSmulLambdaWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Up.U3
open ReciprocityTheory.PGsh.L2
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [Field C] {v : Valuation C NNReal}
  {R : Type} [CommRing R] [Algebra R C]

theorem ReciprocityTheory.PGsh.Up.U3.v_gamma (hv : v.Integers R) (hpv : v (p : C) < 1) {ω : ZMod p → C} (hω : IsTeich v ω)
    {ζ : C} (hζ : IsPrimitiveRoot ζ p) :
    v (∑ a, u0 ω a * ζ ^ a.val) ^ (p - 1) = v (p : C) := by sorry
