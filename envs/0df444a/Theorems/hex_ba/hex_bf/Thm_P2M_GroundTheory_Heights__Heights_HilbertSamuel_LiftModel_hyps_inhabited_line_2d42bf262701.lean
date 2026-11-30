-- Prove2me | Theorems.hex_ba.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_hyps_inhabited_line_2d42bf262701
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_hyps_inhabited_line_2d42bf262701
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:22:46.20481+00:00
-- url     : https://prove2.me/theorems/babf26ff-9bfd-5581-b23d-3a23e34f56f2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model hyps inhabited line 2d42bf262701: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model hyps inhabited line 2d42bf262701
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model hyps inhabited line 2d42bf262701 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model hyps inhabited line 2d42bf262701 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L347-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L347-L363

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_hyps_inhabited_line_2d42bf262701 :
    IsArithVar (mCoordIdeal (ι := GlobalTheory (Fin 2)) ProjLine.y) (1 + 1) ∧ Birational (ι := GlobalTheory (Fin 2)) ProjLine.y ∧
      KH.AmpleV ℚ (KH.genIdeal (ι := GlobalTheory (Fin 2)) ProjLine.y) (fun _ => 1) ∧
      (∃ c : ℕ, 1 ≤ c ∧
        KH.AmpleV ℚ (KH.genIdeal (ι := GlobalTheory (Fin 2)) ProjLine.y) (c • (fun _ => (1 : ℤ)) - fun _ => 1)) ∧
      ∀ ℓ : ℕ, ℓ.Prime → KH.AmpleV (ZMod ℓ) (fibreIdeal (ι := GlobalTheory (Fin 2)) ℓ ProjLine.y) (fun _ => 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftModel».«hyps_inhabited_line» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_hyps_inhabited_line_2d42bf262701
