-- Prove2me | Theorems.hex_7f.hex_26.Thm_LateralTheory_E_L_prim_locPf_inner_sum
-- name    : LateralTheory.E.L_prim_locPf.inner_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:01:08.88947+00:00
-- url     : https://prove2.me/theorems/7f26e10f-7b2c-5a8c-9978-731ad9acba32
-- title:
--   L prim loc Pf: inner sum
-- statement:
--   The L prim loc Pf construction uses the inner sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LPrimLocPf.lean#L72-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LPrimLocPf.lean#L72-L87

import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.L_prim_locPf
variable {q : ℕ} [NeZero q] {A : Type} [CommRing A] (ζ : Prim q A) (x : A)

theorem LateralTheory.E.L_prim_locPf.inner_sum {j : ℕ} (hj0 : 0 < j) (hjq : j < q) :
    ∑ a ∈ Finset.range q, (ζ.1 ^ ((q - 1) * j)) ^ a = 0 := by sorry
