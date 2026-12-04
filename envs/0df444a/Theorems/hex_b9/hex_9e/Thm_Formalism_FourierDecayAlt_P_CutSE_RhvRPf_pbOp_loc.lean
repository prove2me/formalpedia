-- Prove2me | Theorems.hex_b9.hex_9e.Thm_Formalism_FourierDecayAlt_P_CutSE_RhvRPf_pbOp_loc
-- name    : Formalism.FourierDecayAlt.P.CutSE.RhvRPf.pbOp_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:33:06.825337+00:00
-- url     : https://prove2.me/theorems/b99e2b6b-6eda-54f2-b365-b8f17d85b94b
-- title:
--   Rhv RPf: pb Op loc
-- statement:
--   The Rhv RPf construction uses the pb Op loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSRhvR.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSRhvR.lean#L17-L22

import Definitions.hex_61.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSRhR
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_ff.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSRhvR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
open Formalism.FourierDecayAlt.P.CutSE.RhvRPf
open RhRPf

theorem Formalism.FourierDecayAlt.P.CutSE.RhvRPf.pbOp_loc {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (l : Fin r)
    {f₁ f₂ : (Fin r → ℂ) → E} (h : ∀ c ∈ OmX r, f₁ c = f₂ c) {c : Fin r → ℂ} (hc : c ∈ OmX r) :
    pbOp l f₁ c = pbOp l f₂ c := by sorry
