-- Prove2me | Theorems.hex_b1.hex_4e.Thm_Formalism_FourierDecayAlt_P_CutBP_truncated_limit_evaluation_holds
-- name    : Formalism.FourierDecayAlt.P.CutBP.truncated_limit_evaluation_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:01:07.804137+00:00
-- url     : https://prove2.me/theorems/b14ef468-b87c-5163-b2a2-1b2e0d5f7b36
-- title:
--   Cut BP: truncated limit evaluation holds
-- statement:
--   The Cut BP construction uses the truncated limit evaluation holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutLimE.lean#L120-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutLimE.lean#L120-L126

import Definitions.hex_eb.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBP
import Definitions.hex_3e.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGerm
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.truncated_limit_evaluation_holds (p : KB.Pl P Wp Wq) {χ : ℝ → ℝ} (hχ : C6.IsCut0 χ) {F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)}
    (hF : KB.CptCoef p.T.base F) (Y : Finset ℝ) (N : ℕ) : LimEv p χ F Y N := by sorry
