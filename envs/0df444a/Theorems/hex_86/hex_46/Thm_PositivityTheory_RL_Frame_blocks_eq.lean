-- Prove2me | Theorems.hex_86.hex_46.Thm_PositivityTheory_RL_Frame_blocks_eq
-- name    : PositivityTheory.RL.Frame.blocks_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:39:37.879051+00:00
-- url     : https://prove2.me/theorems/864603be-c61b-5c8c-8719-a1ab5a138869
-- title:
--   Frame: blocks eq
-- statement:
--   The Frame construction uses the blocks eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFrame.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFrame.lean#L59-L62

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder MatrixOrder
open Formalism.BasicNotions.TH GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Frame

theorem PositivityTheory.RL.Frame.blocks_eq (r s : ℕ) :
    (Matrix.fromBlocks 1 0 0 (-1) : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ) = Matrix.diagonal (fun a => (sg r s a : ℂ)) := by sorry
