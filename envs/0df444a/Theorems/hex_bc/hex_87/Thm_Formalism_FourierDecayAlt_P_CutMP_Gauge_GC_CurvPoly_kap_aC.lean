-- Prove2me | Theorems.hex_bc.hex_87.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_kap_aC
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.kap_aC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:33:38.668476+00:00
-- url     : https://prove2.me/theorems/bc87e100-c993-5df8-a633-54173fa45600
-- title:
--   Curv Poly: kap a C
-- statement:
--   The Curv Poly construction uses the kap a C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvPoly.lean#L200-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvPoly.lean#L200-L208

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

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.kap_aC : d.κ (fun ρ => ((-2 * M.aC P ρ : ℝ) : ℂ)) =
    (2 : ℂ) • d.κ (fun ρ => ((absTy P ρ : ℝ) : ℂ)) - algebraMap ℂ A (sumU P) := by sorry
