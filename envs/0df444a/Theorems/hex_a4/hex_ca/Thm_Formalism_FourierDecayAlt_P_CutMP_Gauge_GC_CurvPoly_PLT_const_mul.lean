-- Prove2me | Theorems.hex_a4.hex_ca.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_PLT_const_mul
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.PLT.const_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T18:28:16.511096+00:00
-- url     : https://prove2.me/theorems/a4ca6b29-2a63-50d3-9aa3-ccc72803cd27
-- title:
--   PLT: const mul
-- statement:
--   The PLT construction uses the const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvPoly.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvPoly.lean#L37-L39

import Definitions.hex_e6.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPolyCut
import Definitions.hex_44.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPoly
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
noncomputable section
variable {R : Type} [Ring R] [Algebra ℂ R]

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.PLT.const_mul {N : ℕ} {f : ℂ → R} (x : R) (hf : PLT N f) : PLT N (fun s => x * f s) := by sorry
