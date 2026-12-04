-- Prove2me | Theorems.hex_a0.hex_e4.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RadTA_exists_pr
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadTA.exists_pr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:33:46.854808+00:00
-- url     : https://prove2.me/theorems/a0e48115-adda-5e46-9ccc-5a257dff7c26
-- title:
--   Rad TA: exists pr
-- statement:
--   The Rad TA construction uses the exists pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCLRadTAsmA.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCLRadTAsmA.lean#L19-L23

import Definitions.hex_fb.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLRadTCut
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_d8.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedF
import Definitions.hex_3b.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLRadTAsmA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadTA
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadTA.exists_pr {V : Type} [AddCommGroup V] [Module ℂ V] (S : Submodule ℂ V) :
    ∃ Pr : V →ₗ[ℂ] V, (∀ x, Pr x ∈ S) ∧ ∀ x ∈ S, Pr x = x := by sorry
