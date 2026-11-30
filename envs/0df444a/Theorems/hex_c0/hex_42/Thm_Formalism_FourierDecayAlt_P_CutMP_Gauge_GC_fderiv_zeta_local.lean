-- Prove2me | Theorems.hex_c0.hex_42.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_fderiv_zeta_local
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.fderiv_zeta_local
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:05:18.021494+00:00
-- url     : https://prove2.me/theorems/c0429461-96bb-51cd-bf49-8a838a43393a
-- title:
--   GC: fderiv zeta local
-- statement:
--   The GC construction uses the fderiv zeta local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCModelLocal.lean#L59-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCModelLocal.lean#L59-L90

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
variable {r : ℕ} {TT : ℝ}

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.fderiv_zeta_local {f₁ f₂ : MA.Qp r TT → ℂ} (hf₁ : f₁ ∈ MA.smSub r TT) (hf₂ : f₂ ∈ MA.smSub r TT)
    (c : Fin r → ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hag : ∀ q : MA.Qp r TT, q.1.1 = c → q.1.2 ∈ V → f₁ q = f₂ q)
    (q : MA.Qp r TT) (hq : q.1.1 = c) (hqV : q.1.2 ∈ V) (w : ℂ) :
    fderiv ℝ (MA.ext f₁) q.1 ((0 : Fin r → ℂ), w) = fderiv ℝ (MA.ext f₂) q.1 ((0 : Fin r → ℂ), w) := by sorry
