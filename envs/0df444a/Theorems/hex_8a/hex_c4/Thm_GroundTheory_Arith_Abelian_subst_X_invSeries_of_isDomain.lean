-- Prove2me | Theorems.hex_8a.hex_c4.Thm_GroundTheory_Arith_Abelian_subst_X_invSeries_of_isDomain
-- name    : GroundTheory.Arith.Abelian.subst_X_invSeries_of_isDomain
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:21:47.303134+00:00
-- url     : https://prove2.me/theorems/8ac4ac54-9a21-50af-acc2-523ed0088f37
-- title:
--   Abelian: subst X inv Series of is Domain
-- statement:
--   The Abelian construction uses the subst X inv Series of is Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupInverse.lean#L134-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupInverse.lean#L134-L206

import Mathlib
import Definitions.hex_29.hex_5d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupLaw
import Definitions.hex_a3.hex_10.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

theorem GroundTheory.Arith.Abelian.subst_X_invSeries_of_isDomain [IsDomain R] (h2 : (2 : R) ≠ 0) :
    MvPowerSeries.subst ![PowerSeries.X, invSeries W] (addSeries W) = (0 : PowerSeries R) := by sorry
