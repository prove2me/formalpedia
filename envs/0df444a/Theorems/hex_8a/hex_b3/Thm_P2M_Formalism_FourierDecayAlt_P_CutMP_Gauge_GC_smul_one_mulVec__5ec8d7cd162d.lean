-- Prove2me | Theorems.hex_8a.hex_b3.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_smul_one_mulVec__5ec8d7cd162d
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_smul_one_mulVec__5ec8d7cd162d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:55:53.703648+00:00
-- url     : https://prove2.me/theorems/8ab3a368-97e9-5301-804c-e3e6af732629
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC smul one mul Vec  5ec8d7cd162d: P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC smul one mul Vec  5ec8d7cd162d
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC smul one mul Vec  5ec8d7cd162d construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC smul one mul Vec  5ec8d7cd162d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRSec.lean#L235-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRSec.lean#L235-L237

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

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_smul_one_mulVec__5ec8d7cd162d {k : ℕ} (c : ℂ) (u : Fin (k + 1) → ℂ) :
    (c • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) *ᵥ u = c • u := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«Gauge».«GC».«smul_one_mulVec'» := P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_smul_one_mulVec__5ec8d7cd162d
