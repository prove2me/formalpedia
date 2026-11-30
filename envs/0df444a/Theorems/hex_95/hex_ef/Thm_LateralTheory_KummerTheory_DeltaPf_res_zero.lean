-- Prove2me | Theorems.hex_95.hex_ef.Thm_LateralTheory_KummerTheory_DeltaPf_res_zero
-- name    : LateralTheory.KummerTheory.DeltaPf.res_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:27:04.850371+00:00
-- url     : https://prove2.me/theorems/95ef01ad-7b4d-566b-aaa3-f440064a88fc
-- title:
--   Delta Pf: res zero
-- statement:
--   The Delta Pf construction uses the res zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DeltaPf.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DeltaPf.lean#L26-L26

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_91.hex_18.Def_Development_EtaleCohomology_KummerTheory_DeltaPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DeltaPf
open LateralTheory.KummerTheory LateralTheory.KummerTheory.ContCut
variable {R : Type} [CommRing R]

theorem LateralTheory.KummerTheory.DeltaPf.res_zero {F : Shv R} {V U : Scheme.{0}} (a : V ⟶ U) : Sec.res a (0 : Sec F U) = 0 := by sorry
