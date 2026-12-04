-- Prove2me | Theorems.hex_d0.hex_38.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_jV_smul__2c1c92f97477
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_jV_smul__2c1c92f97477
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:55:53.631255+00:00
-- url     : https://prove2.me/theorems/d038b5ce-78b0-555d-bcbb-bf9bdf212559
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC j V smul  2c1c92f97477: P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC j V smul  2c1c92f97477
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC j V smul  2c1c92f97477 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC j V smul  2c1c92f97477 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRSec.lean#L230-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRSec.lean#L230-L233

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec
open Formalism.FourierDecayAlt.P.GTRRSecH

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_jV_smul__2c1c92f97477 {k r : ℕ} (c : ℂ) (u : Fin (k + 1) → ℂ) : jV k r (c • u) = c • jV k r u := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«Gauge».«GC».«jV_smul'» := P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_jV_smul__2c1c92f97477
