-- Prove2me | Theorems.hex_7c.hex_26.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_QQr
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.entOK_QQr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:08:26.031537+00:00
-- url     : https://prove2.me/theorems/7c26ce03-9b97-4a5e-8df2-b457f24ee39e
-- title:
--   GC: ent OK QQr
-- statement:
--   The GC construction uses the ent OK QQr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCModelLocal.lean#L235-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCModelLocal.lean#L235-L266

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

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.entOK_QQr (Y : ℂ) (a b : Fin 2) : EntOK P (MA.QQr P (MA.DQ P) Y a b) := by sorry
