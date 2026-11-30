-- Prove2me | Theorems.hex_4c.hex_90.Thm_GroundTheory_Arith_Abelian_wAt_eq_pow_mul
-- name    : GroundTheory.Arith.Abelian.wAt_eq_pow_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:40:46.993658+00:00
-- url     : https://prove2.me/theorems/4c9096e8-3166-523d-b627-3c377ab33aba
-- title:
--   Abelian: w At eq pow mul
-- statement:
--   The Abelian construction uses the w At eq pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L432-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L432-L436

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

theorem GroundTheory.Arith.Abelian.wAt_eq_pow_mul {τ : Type*} {u : MvPowerSeries τ R}
    (hu : MvPowerSeries.constantCoeff u = 0) :
    wAt W u = u ^ 3 * PowerSeries.subst u (formalV W) := by sorry
