-- Prove2me | Theorems.hex_90.hex_9a.Thm_PositivityTheory_RL_Frame_inertia_le
-- name    : PositivityTheory.RL.Frame.inertia_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:57:36.83811+00:00
-- url     : https://prove2.me/theorems/909a5717-b4d1-5779-95bc-9ff6e94fd30b
-- title:
--   Frame: inertia le
-- statement:
--   The Frame construction uses the inertia le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFrame.lean#L18-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFrame.lean#L18-L55

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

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

theorem PositivityTheory.RL.Frame.inertia_le {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (d : α → ℝ) (e : β → ℝ)
    (G : Matrix β α ℂ) (h : Gᴴ * Matrix.diagonal (fun b => (e b : ℂ)) * G = Matrix.diagonal (fun a => (d a : ℂ))) :
    Fintype.card {a // 0 < d a} ≤ Fintype.card {b // 0 < e b} := by sorry
