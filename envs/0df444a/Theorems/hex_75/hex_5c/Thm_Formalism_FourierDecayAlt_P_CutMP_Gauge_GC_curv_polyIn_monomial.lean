-- Prove2me | Theorems.hex_75.hex_5c.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_curv_polyIn_monomial
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.curv_polyIn_monomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:34:01.586258+00:00
-- url     : https://prove2.me/theorems/755c70b2-602e-5bb7-8bb1-599e1b72fa26
-- title:
--   GC: curv poly In monomial
-- statement:
--   The GC construction uses the curv poly In monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvRTT.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvRTT.lean#L27-L31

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

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.curv_polyIn_monomial (n : ℕ) (x : R) : PolyIn (fun s => s ^ n • x) n := by sorry
