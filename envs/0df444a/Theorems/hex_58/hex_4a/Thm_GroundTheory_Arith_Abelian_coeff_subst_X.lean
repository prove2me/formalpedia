-- Prove2me | Theorems.hex_58.hex_4a.Thm_GroundTheory_Arith_Abelian_coeff_subst_X
-- name    : GroundTheory.Arith.Abelian.coeff_subst_X
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:50:45.3349+00:00
-- url     : https://prove2.me/theorems/584a5e49-eea8-4323-86f9-27b66faa1e9c
-- title:
--   Abelian: coeff subst X
-- statement:
--   The Abelian construction uses the coeff subst X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L84-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L84-L94

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

theorem GroundTheory.Arith.Abelian.coeff_subst_X {σ : Type*} [DecidableEq σ] (i : σ) (f : PowerSeries R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries σ R) f) =
      if d = Finsupp.single i (d i) then PowerSeries.coeff (d i) f else 0 := by sorry
