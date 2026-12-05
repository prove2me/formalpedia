-- Prove2me | Theorems.hex_9a.hex_b0.Thm_Formalism_FourierDecayAlt_P_CutBP_residual_pairing_eq_integral
-- name    : Formalism.FourierDecayAlt.P.CutBP.residual_pairing_eq_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:57:43.61748+00:00
-- url     : https://prove2.me/theorems/9ab0f789-777c-5bce-ae91-d6784f769f69
-- title:
--   Cut BP: residual pairing eq integral
-- statement:
--   The Cut BP construction uses the residual pairing eq integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutLimEvT.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutLimEvT.lean#L21-L25

import Definitions.hex_f6.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimET
import Definitions.hex_73.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimEvT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.residual_pairing_eq_integral (p : KB.Pl P Wp Wq) {H : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} (hH : B.CkOn ⊤ (B.GV P.k P.r) H)
    {w : List C.Letter} (hw : KB.CutWord P p.l0 w) : p.RR H 0 w [] [] = ∫ q, levelZeroRadialIntegral p w H q := by sorry
