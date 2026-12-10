-- Prove2me | Theorems.hex_d5.hex_68.Thm_GlobalTheory_OrthFrames_exists_sgn_frame
-- name    : GlobalTheory.OrthFrames.exists_sgn_frame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:29:36.832514+00:00
-- url     : https://prove2.me/theorems/d5682396-affa-52f4-a272-bd070b58986c
-- title:
--   Orth Frames: exists sgn frame
-- statement:
--   The Orth Frames construction uses the exists sgn frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramMatrixOfMassFrameDiagonal.lean#L50-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramMatrixOfMassFrameDiagonal.lean#L50-L100

import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_36.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramMatrixOfMassFrameDiagonal
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.OrthFrames
open Matrix
open scoped ComplexConjugate

theorem GlobalTheory.OrthFrames.exists_sgn_frame {r : ℕ} (N : Matrix (Fin r) (Fin r) ℂ) (hN : N.IsHermitian) (hd : N.det ≠ 0) :
    ∃ (X : Matrix (Fin r) (Fin r) ℂ) (p : ℕ),
      Xᴴ * N * X = diagonal fun a : Fin r => ((ReciprocityTheory.ChartRestriction.G.FD.sgn p (a : ℕ) : ℝ) : ℂ) := by sorry
