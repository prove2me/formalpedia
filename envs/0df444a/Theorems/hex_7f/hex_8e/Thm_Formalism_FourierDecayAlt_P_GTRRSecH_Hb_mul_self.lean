-- Prove2me | Theorems.hex_7f.hex_8e.Thm_Formalism_FourierDecayAlt_P_GTRRSecH_Hb_mul_self
-- name    : Formalism.FourierDecayAlt.P.GTRRSecH.Hb_mul_self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:19:50.12961+00:00
-- url     : https://prove2.me/theorems/7f8e8f33-c247-515e-975a-af1860bffcab
-- title:
--   GTRRSec H: Hb mul self
-- statement:
--   The GTRRSec H construction uses the Hb mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRSec.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRSec.lean#L22-L27

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_69.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GTRRSecH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.GTRRSecH.Hb_mul_self : Hb k * Hb k = 1 := by sorry
