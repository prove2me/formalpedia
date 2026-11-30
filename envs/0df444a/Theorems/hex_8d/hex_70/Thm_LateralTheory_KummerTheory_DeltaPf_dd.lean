-- Prove2me | Theorems.hex_8d.hex_70.Thm_LateralTheory_KummerTheory_DeltaPf_dd
-- name    : LateralTheory.KummerTheory.DeltaPf.dd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:26:58.02196+00:00
-- url     : https://prove2.me/theorems/8d705b66-9248-5a06-b545-c4c74b6b4dbf
-- title:
--   Delta Pf: dd
-- statement:
--   The Delta Pf construction uses the dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DeltaPf.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DeltaPf.lean#L35-L37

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

theorem LateralTheory.KummerTheory.DeltaPf.dd (I : Cx R) (i j k : ℤ) {U : Scheme.{0}} (x : Sec (I.X i) U) :
    Sec.map (I.d j k) (Sec.map (I.d i j) x) = 0 := by sorry
