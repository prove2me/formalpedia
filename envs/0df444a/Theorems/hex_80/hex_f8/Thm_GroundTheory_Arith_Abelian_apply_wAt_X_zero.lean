-- Prove2me | Theorems.hex_80.hex_f8.Thm_GroundTheory_Arith_Abelian_apply_wAt_X_zero
-- name    : GroundTheory.Arith.Abelian.apply_wAt_X_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:26:04.840522+00:00
-- url     : https://prove2.me/theorems/80f8b893-5bca-46ec-9955-48fb697875f0
-- title:
--   Abelian: apply w At X zero
-- statement:
--   The Abelian construction uses the apply w At X zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupInverse.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupInverse.lean#L38-L40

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
variable {T : Type*} [CommRing T] [Algebra R T] (ψ : MvPowerSeries (Fin 2) R →ₐ[R] T)

theorem GroundTheory.Arith.Abelian.apply_wAt_X_zero :
    ψ (wAt W (MvPowerSeries.X 0)) = ψ (addSlope W) * ψ (MvPowerSeries.X 0) + ψ (addIntercept W) := by sorry
