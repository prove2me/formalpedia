-- Prove2me | Theorems.hex_d5.hex_36.Thm_PositivityTheory_RL_Frame_diag_ex
-- name    : PositivityTheory.RL.Frame.diag_ex
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:57:35.926759+00:00
-- url     : https://prove2.me/theorems/d536afb2-affa-571f-8685-0f6491607827
-- title:
--   Frame: diag ex
-- statement:
--   The Frame construction uses the diag ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFrame.lean#L88-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFrame.lean#L88-L128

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

theorem PositivityTheory.RL.Frame.diag_ex {n : ℕ} (M φ : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) (hφ : φ * φ = 1) (hN : (M * φ).PosDef) :
    ∃ (C : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ), (∀ i, d i = 1 ∨ d i = -1) ∧
      Cᴴ * M * C = Matrix.diagonal (fun i => (d i : ℂ)) ∧ φ * C = C * Matrix.diagonal (fun i => (d i : ℂ)) := by sorry
