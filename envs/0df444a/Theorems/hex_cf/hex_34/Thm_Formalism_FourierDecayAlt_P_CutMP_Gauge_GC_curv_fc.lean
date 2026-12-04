-- Prove2me | Theorems.hex_cf.hex_34.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_curv_fc
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.curv_fc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T18:11:42.464513+00:00
-- url     : https://prove2.me/theorems/cf342eac-adde-5594-a77d-7a96aa730df9
-- title:
--   GC: curv fc
-- statement:
--   The GC construction uses the curv fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvBlock.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvBlock.lean#L23-L25

import Definitions.hex_e0.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvCut
import Definitions.hex_86.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvBlock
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
open Formalism.FourierDecayAlt.P.NFx4.NO
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.curv_fc {x y : A} (hx : x ∈ ({d.L.ζ, d.L.ζi, d.L.ζb, d.L.ζbi, d.L.GG, d.L.GGi} : Set A))
    (hy : y ∈ ({d.L.ζ, d.L.ζi, d.L.ζb, d.L.ζbi, d.L.GG, d.L.GGi} : Set A)) : Commute x y := by sorry
