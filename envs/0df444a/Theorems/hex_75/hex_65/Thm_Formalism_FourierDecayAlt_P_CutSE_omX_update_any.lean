-- Prove2me | Theorems.hex_75.hex_65.Thm_Formalism_FourierDecayAlt_P_CutSE_omX_update_any
-- name    : Formalism.FourierDecayAlt.P.CutSE.omX_update_any
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:27:37.95682+00:00
-- url     : https://prove2.me/theorems/7565082c-4b0e-5561-856b-8a18e7c96ddd
-- title:
--   Cut SE: om X update any
-- statement:
--   The Cut SE construction uses the om X update any property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEPairAtDeriv.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEPairAtDeriv.lean#L73-L79

import Definitions.hex_df.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSELeib
import Definitions.hex_ec.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEPairAtDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD

theorem Formalism.FourierDecayAlt.P.CutSE.omX_update_any {r : ℕ} (y : Fin r → ℂ) (l : Fin r) {t : ℂ} (ht : t ≠ 0)
    (h : Function.update y l t ∉ OmX r) (s : ℂ) : Function.update y l s ∉ OmX r := by sorry
