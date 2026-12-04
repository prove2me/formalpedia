-- Prove2me | Theorems.hex_ab.hex_8f.Thm_Formalism_FourierDecayAlt_P_LastBlockContinuity_vec_rep
-- name    : Formalism.FourierDecayAlt.P.LastBlockContinuity.vec_rep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:12:24.003541+00:00
-- url     : https://prove2.me/theorems/ab8f1a7e-90f5-567d-84fb-845b07cb8c0c
-- title:
--   Last Block Continuity: vec rep
-- statement:
--   The Last Block Continuity construction uses the vec rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OmLongContinuousOn.lean#L50-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OmLongContinuousOn.lean#L50-L70

import Definitions.hex_a6.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensityOfParts
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Definitions.hex_ba.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBTAsm
import Definitions.hex_14.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaCompactSupport
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_1c.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmLongContinuousOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LastBlockContinuity
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem Formalism.FourierDecayAlt.P.LastBlockContinuity.vec_rep (β : ℂ) (hβ : β ≠ 0) {n : ℕ} (Ψ : G.Mat n → V) (hΨ : PBJ.KCls Ψ) (h : C.LPt)
    (hh : ∀ b ∈ h, 1 ≤ b.1 ∧ b.2 ≠ 0) (m : ℕ) (hn : D.ptSize h + (m + 1) = n) :
    ∃ (κ : ℂ) (Ψ' : G.Mat (m + 1) → V), κ ≠ 0 ∧
      (∀ a : ℝ, ∃ K : ℝ, Continuous Ψ' ∧ ∀ Z, ‖Ψ' Z‖ ≤ K * (1 + ‖Z‖) ^ (-a)) ∧
      ∀ c : ℂ, c ≠ 0 → ∀ (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ), U.hMat σ d = D.ptMatN (h ++ [(m + 1, c)]) n →
        U.PhiTop (p := n) (s := 0) β σ d Ψ (fun x => x.elim0) = κ • G.OmLong β m Ψ' c := by sorry
