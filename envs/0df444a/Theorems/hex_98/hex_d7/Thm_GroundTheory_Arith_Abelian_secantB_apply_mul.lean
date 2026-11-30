-- Prove2me | Theorems.hex_98.hex_d7.Thm_GroundTheory_Arith_Abelian_secantB_apply_mul
-- name    : GroundTheory.Arith.Abelian.secantB_apply_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:24:52.808758+00:00
-- url     : https://prove2.me/theorems/98d7049f-c79e-5dc0-b65a-c7975b7d77b0
-- title:
--   Abelian: secant B apply mul
-- statement:
--   The Abelian construction uses the secant B apply mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupInverse.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupInverse.lean#L52-L56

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

theorem GroundTheory.Arith.Abelian.secantB_apply_mul :
    secantB (W.map (algebraMap R T)) (ψ (addSlope W)) *
      ψ (MvPowerSeries.invOfUnit (secantB (W.map MvPowerSeries.C) (addSlope W)) 1) = 1 := by sorry
