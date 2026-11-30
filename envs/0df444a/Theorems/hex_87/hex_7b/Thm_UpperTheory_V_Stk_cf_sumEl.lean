-- Prove2me | Theorems.hex_87.hex_7b.Thm_UpperTheory_V_Stk_cf_sumEl
-- name    : UpperTheory.V.Stk.cf_sumEl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:21:13.869395+00:00
-- url     : https://prove2.me/theorems/877bbe5d-1d6f-44da-8d97-4c20dacbc07f
-- title:
--   Stk: cf sum El
-- statement:
--   The Stk construction uses the cf sum El property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerElements/SamePrimesMulPow.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerElements/SamePrimesMulPow.lean#L57-L59

import Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar
import Definitions.hex_56.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_SamePrimesMulPow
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
open UpperTheory UpperTheory.V UpperTheory.V.Stk
open UpperTheory.V.Bern
variable {G Γ : Type} [Group G] [Group Γ]

theorem UpperTheory.V.Stk.cf_sumEl (R : Type) [CommRing R] {M : ℕ} [NeZero M] (φ : (ZMod M)ˣ →* Γ) (f : ZMod M → ℤ) :
    cf R Γ (sumEl φ f) = sumEl φ fun b => (f b : R) := by sorry
