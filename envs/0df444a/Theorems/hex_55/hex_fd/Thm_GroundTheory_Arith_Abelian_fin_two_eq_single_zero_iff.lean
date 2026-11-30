-- Prove2me | Theorems.hex_55.hex_fd.Thm_GroundTheory_Arith_Abelian_fin_two_eq_single_zero_iff
-- name    : GroundTheory.Arith.Abelian.fin_two_eq_single_zero_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:39:47.199391+00:00
-- url     : https://prove2.me/theorems/55fdd008-8662-5830-9fe5-533df5654a6d
-- title:
--   Abelian: fin two eq single zero iff
-- statement:
--   The Abelian construction uses the fin two eq single zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L107-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L107-L110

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

theorem GroundTheory.Arith.Abelian.fin_two_eq_single_zero_iff (d : Fin 2 →₀ ℕ) : d = Finsupp.single 0 (d 0) ↔ d 1 = 0 := by sorry
