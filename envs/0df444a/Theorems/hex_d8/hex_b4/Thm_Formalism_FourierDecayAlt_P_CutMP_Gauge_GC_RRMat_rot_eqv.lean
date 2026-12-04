-- Prove2me | Theorems.hex_d8.hex_b4.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_rot_eqv
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat.rot_eqv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:24:06.641305+00:00
-- url     : https://prove2.me/theorems/d8b4b8c3-a4fa-5f88-9dac-b176ec11d89d
-- title:
--   RRMat: rot eqv
-- statement:
--   The RRMat construction uses the rot eqv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRMatFrom.lean#L58-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRMatFrom.lean#L58-L73

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_b1.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolPhaseRel
import Definitions.hex_a7.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRMatFrom
import Theorems.hex_cc.hex_e1.Thm_Formalism_FourierDecayAlt_P_Fr9_zc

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat.rot_eqv (hS : GTRRSec) (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π')
    (hsec : Bs.μsec = TheSec.theSection P.k P.r Bs.z Bs.z') (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π')
    (c : Fin P.r → ℂ) (hc : c ∈ OmX P.r) (ζ : ℂ) (hζ : P.TT < Complex.normSq ζ) (φ : ℝ) :
    (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (NF.muZ P.k P.r Bs.μsec ζ * zc P.k P.r φ) =
      rotA P Bs φ ((Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c
        (NF.muZ P.k P.r Bs.μsec (ζ * Complex.exp ((φ : ℂ) * Complex.I)))) := by sorry
