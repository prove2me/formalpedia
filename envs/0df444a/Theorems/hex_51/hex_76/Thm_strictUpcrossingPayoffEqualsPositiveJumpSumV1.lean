-- Prove2me | Theorems.hex_51.hex_76.Thm_strictUpcrossingPayoffEqualsPositiveJumpSumV1
-- name    : strictUpcrossingPayoffEqualsPositiveJumpSumV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:09:11.828609+00:00
-- url     : https://prove2.me/theorems/517622f2-2c4e-52be-aa37-571caf222b73
-- title:
--   Pathwise compensation sum selects the actual first crossing jump
-- statement:
--   A payoff that vanishes when the proposed post-jump value is at or below the barrier has the same value at the first strict upcrossing as its sum over positive jumps with no earlier upcrossing. The payoff is zero if there is no finite crossing with positive overshoot.
-- source:
--   Kyprianou (2006), Theorem 7.7

import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
open Set Filter
open scoped NNReal
set_option autoImplicit false
open scoped Topology ENNReal
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem strictUpcrossingPayoffEqualsPositiveJumpSumV1
    {Ω : Type} (X Xleft : NNReal → Ω → Real) (w : Ω)
    (x : Real) (h0 : X 0 w ≤ x)
    (hLeft : ∀ t : NNReal, 0 < t → Tendsto (fun s => X s w)
      (nhdsWithin t (Iio t)) (nhds (Xleft t w)))
    (reward : NNReal → Real → ENNReal)
    (hReward : ∀ t z, Xleft t w + z ≤ x → reward t z = 0) :
    let death : Ω → WithTop NNReal := fun _ => ⊤
    let τ := Kyprianou.Ch05.passageFiniteTime X death x w
    (∑' t : NNReal, if
       (0 < t ∧ (∀ s < t, X s w ≤ x) ∧ Xleft t w < X t w)
      then reward t (X t w - Xleft t w) else 0) =
    if Kyprianou.Ch05.PassageFinite X death x w ∧ x < X τ w
      then reward τ (X τ w - Xleft τ w) else 0 := by sorry
