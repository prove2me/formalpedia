-- Prove2me | Theorems.hex_88.hex_36.Thm_Formalism_FourierDecayAlt_P_CutMP_TemperedBoundGL3_br2
-- name    : Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3.br2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T18:10:36.475292+00:00
-- url     : https://prove2.me/theorems/8836d5d1-9c99-5f24-ab38-f8f6a5f224ed
-- title:
--   Tempered Bound GL3: br2
-- statement:
--   The Tempered Bound GL3 construction uses the br2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianInvariantCellAction.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianInvariantCellAction.lean#L43-L57

import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_9b.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvOther
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_82.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResGDifferentiableAt
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Theorems.hex_a9.hex_50.Thm_Formalism_FourierDecayAlt_P_Fr5_w1
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3
noncomputable section
variable {k r : ℕ}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3.br2 (l : Fin r) (Θ : (Mx k r → X) → (Mx k r → X)) (hS : Formalism.FourierDecayAlt.P5.SmulC Θ) (c : Fin r → ℂ)
    (hL : ∀ f : Mx k r → X,
      Θ (fun x => f (wCell k r l.castSucc c * x)) = fun x => Θ f (wCell k r l.castSucc c * x))
    (J : Mx k r → X) (g : Mx k r) :
    resG k r l.succ (Θ J) c g =
      ((‖c l‖ ^ (Mdim k r l - 1) : ℝ) : ℂ) • Θ (resG k r l.castSucc J c) (w1 k r l (c l) * g) := by sorry
