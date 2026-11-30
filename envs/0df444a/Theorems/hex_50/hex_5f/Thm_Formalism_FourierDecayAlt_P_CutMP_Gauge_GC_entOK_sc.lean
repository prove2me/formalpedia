-- Prove2me | Theorems.hex_50.hex_5f.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_sc
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.entOK_sc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:06:42.053171+00:00
-- url     : https://prove2.me/theorems/505fb7b3-7169-4a33-8630-2afd6c8ee74d
-- title:
--   GC: ent OK sc
-- statement:
--   The GC construction uses the ent OK sc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCModelLocal.lean#L158-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCModelLocal.lean#L158-L164

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_d1.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
variable (P : M.Par)

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.entOK_sc (w : (MA.DQ P).Pr) (hw : LocOpQ w.1) : EntOK P (MA.sc P (MA.DQ P) w) := by sorry
