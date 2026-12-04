-- Prove2me | Theorems.hex_9d.hex_84.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_C2
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.C2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:34:02.456992+00:00
-- url     : https://prove2.me/theorems/9d84f108-8c57-509b-a13c-af6257f2dcb1
-- title:
--   Curv Poly: C2
-- statement:
--   The Curv Poly construction uses the C2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvPoly.lean#L210-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvPoly.lean#L210-L222

import Definitions.hex_e6.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPolyCut
import Definitions.hex_44.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPoly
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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.C2 (hRel : d.Rel) (hTT : d.L.TT = (P.TT : ℂ)) :
    d.L.GG * (d.L.nabs * (d.L.ζb * d.L.GGi) + d.L.ζ * d.L.GGi * d.L.nab) +
      d.L.GG * d.κ (fun ρ => ((absTy P ρ : ℝ) : ℂ)) * (d.L.ζ * d.L.GGi * (d.L.ζb * d.L.GGi)) +
      d.L.GGi * d.κ (fun ρ => (P.TT : ℂ) * (((absTy P ρ : ℝ) : ℂ) - 1 - sumU P)) = ThetaC d := by sorry
