-- Prove2me | Theorems.hex_a3.hex_ee.Thm_PositivityTheory_RL_frame_iff_smul
-- name    : PositivityTheory.RL.frame_iff_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:29:43.198149+00:00
-- url     : https://prove2.me/theorems/a3eebf55-45a7-5a5b-81d0-2a52be8fb82f
-- title:
--   RL: frame iff smul
-- statement:
--   The RL construction uses the frame iff smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLines.lean#L255-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLines.lean#L255-L269

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.RL
variable {R S : ℕ} {β : Type} [Fintype β] [DecidableEq β]

theorem PositivityTheory.RL.frame_iff_smul {b : ℂ} {M : Matrix β β ℂ} {C : Matrix β (Ix R S) ℂ} (hC : IsFrame (b • M) C) {g : Matrix β β ℂ}
    {h : Mat R S} (hg : g * C = C * h) : gᵀ * M * g.map star = M ↔ hᴴ * Jm R S * h = Jm R S := by sorry
