-- Prove2me | Theorems.hex_6e.hex_77.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_apply_line_5e444ea15953
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_apply_line_5e444ea15953
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:23:34.011172+00:00
-- url     : https://prove2.me/theorems/6e77c027-a103-4050-ba48-7bfa9b2a72f7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model apply line 5e444ea15953: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model apply line 5e444ea15953
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model apply line 5e444ea15953 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model apply line 5e444ea15953 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L365-L372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L365-L372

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_apply_line_5e444ea15953 (h : LiftModel.Statement) :
    ∃ (a : ℕ) (ι' : Type) (_ : Fintype ι') (x' : ι' → ProjLine.FnField),
      1 ≤ a ∧ (∀ j, x' j ∈ chartLat ProjLine.y (a • fun _ : Unit => (1 : ℤ)) 1) ∧
        KH.GeneratesOn ProjLine.y (a • fun _ : Unit => (1 : ℤ)) x' ∧
        Birational (fun p : Σ _ : Unit, ι' => x' p.2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftModel».«apply_line» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_apply_line_5e444ea15953
