-- Prove2me | Theorems.hex_8b.hex_6f.Thm_QseriesFormalization_Ch10_detPhi_eps_right
-- name    : QseriesFormalization.Ch10.detPhi_eps_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:48:51.315861+00:00
-- url     : https://prove2.me/theorems/8b6fd324-091d-5388-9ef9-73ff2350bc85
-- title:
--   Ch10: det Phi eps right
-- statement:
--   The Ch10 construction uses the det Phi eps right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_ShintaniSector.lean#L51-L55
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_ShintaniSector.lean#L51-L55

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_11.hex_38.Def_QseriesFormalization_Ch10_EmbeddingSigns
import Mathlib.Data.ZMod.Basic
import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.detPhi_eps_right (u v : PhiInt) :
    detPhi u (PhiInt.eps * v) =
      u.a * (v.a + 2 * v.b) - u.b * (v.a + v.b) := by sorry
