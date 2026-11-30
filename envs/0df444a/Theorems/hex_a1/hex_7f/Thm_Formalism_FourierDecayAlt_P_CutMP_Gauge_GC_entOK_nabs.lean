-- Prove2me | Theorems.hex_a1.hex_7f.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_nabs
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.entOK_nabs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:04:59.867628+00:00
-- url     : https://prove2.me/theorems/a17f79e8-c8c8-5032-b5b4-a49bd9f26b6f
-- title:
--   GC: ent OK nabs
-- statement:
--   The GC construction uses the ent OK nabs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCModelLocal.lean#L209-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCModelLocal.lean#L209-L215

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

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.entOK_nabs : EntOK P (MA.nabsA P (MA.DQ P)) := by sorry
