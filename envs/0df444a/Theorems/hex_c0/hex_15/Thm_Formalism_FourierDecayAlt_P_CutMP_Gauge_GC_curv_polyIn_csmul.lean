-- Prove2me | Theorems.hex_c0.hex_15.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_curv_polyIn_csmul
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.curv_polyIn_csmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:28:07.198936+00:00
-- url     : https://prove2.me/theorems/c015f0ce-acd7-5507-a892-d18fb9a747ef
-- title:
--   GC: curv poly In csmul
-- statement:
--   The GC construction uses the curv poly In csmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvRTT.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvRTT.lean#L19-L21

import Definitions.hex_e0.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvCut
import Definitions.hex_f5.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvRTT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
open Formalism.FourierDecayAlt.P.MAx3.G
variable {R : Type} [Ring R] [Algebra ℂ R]

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.curv_polyIn_csmul {f : ℂ → R} {d : ℕ} (c : ℂ) (hf : PolyIn f d) : PolyIn (fun s => c • f s) d := by sorry
