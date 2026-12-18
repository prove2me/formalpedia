-- Prove2me | Theorems.hex_62.hex_aa.Thm_SellSuppInfo_error_event_supplement
-- name    : SellSuppInfo.error_event_supplement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:09:23.147634+00:00
-- url     : https://prove2.me/theorems/62aa65e3-7da6-5037-86e0-5ca8d321343b
-- title:
--   A low-type error yields a supplement valued only by that type
-- statement:
--   Suppose a positive-probability overlap of private messages in some state has the low type choosing a wrong action and the high type strictly preferring the correct one. There exists a supplement satisfying $$V_L(\sigma)>0,\qquad V_H(\sigma)=0.$$ This is the signal used to rule out optimal exclusion.
-- source:
--   Skënderaj, Selling Supplemental Information, https://arxiv.org/pdf/2511.14103v3, proof of Theorem 2(iii), pp. 44–45.

import Definitions.hex_38.hex_55.Def_SellSuppInfo_TwoType
open SellSuppInfo

theorem SellSuppInfo.error_event_supplement {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A) (πL πH : Signal Ω) (a : Set (Ω × unitInterval) → A)
    (ha : IsInterimSelection D a) (ω : Ω) (sL : Set (Ω × unitInterval)) (hsL : sL ∈ πL.msgs) (sH : Set (Ω × unitInterval)) (hsH : sH ∈ πH.msgs)
    (hp : 0 < condProb (sL ∩ sH) ω) (hw : a sL ≠ D.aStar ω)
    (hr : ∀ b : A, b ≠ D.aStar ω → payoffAt D sH b < payoffAt D sH (D.aStar ω)) :
    ∃ σ : Signal Ω, 0 < V D σ πL ∧ V D σ πH = 0 := by sorry
