-- Prove2me | Theorems.hex_61.hex_b3.Thm_UpperTheory_V_Stk_single_inv_mul_groupRingSumOverUnitsInv
-- name    : UpperTheory.V.Stk.single_inv_mul_groupRingSumOverUnitsInv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:20:58.517177+00:00
-- url     : https://prove2.me/theorems/61b3feb8-4e1c-439f-843c-76e94fd9b404
-- title:
--   Stk: single inv mul group Ring Sum Over Units Inv
-- statement:
--   The Stk construction uses the single inv mul group Ring Sum Over Units Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerElements/SingleInvMulGroupRingSumOverUnitsInv.lean#L5-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerElements/SingleInvMulGroupRingSumOverUnitsInv.lean#L5-L18

import Definitions.hex_56.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_SamePrimesMulPow
import Definitions.hex_d5.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_SingleInvMulGroupRingSumOverUnitsInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.Stk

theorem UpperTheory.V.Stk.single_inv_mul_groupRingSumOverUnitsInv :
    ∀ (M a : ℕ) [NeZero M] (ha : a.Coprime M) (R Γ : Type) [CommRing R] [Group Γ] (φ : (ZMod M)ˣ →* Γ) (c : R)
      (f : ZMod M → R),
      MonoidAlgebra.single (φ (ZMod.unitOfCoprime a ha))⁻¹ c * sumEl φ f = sumEl φ fun b => c * f (yCl a b) := by sorry
