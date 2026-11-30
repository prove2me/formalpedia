-- Prove2me | Theorems.hex_62.hex_eb.Thm_GlobalTheory_CholFrame_det_firstGram_chol
-- name    : GlobalTheory.CholFrame.det_firstGram_chol
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:00:07.895398+00:00
-- url     : https://prove2.me/theorems/62eb104e-dda2-5395-a330-c9ae81fc7613
-- title:
--   Chol Frame: det first Gram chol
-- statement:
--   The Chol Frame construction uses the det first Gram chol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineGramCurvatureFormula.lean#L91-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineGramCurvatureFormula.lean#L91-L100

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CholFrame

theorem GlobalTheory.CholFrame.det_firstGram_chol {N k : ℕ} (hk : k ≤ N) (S : Matrix (Fin N) (Fin N) ℂ)
    (hS : S.BlockTriangular id) :
    (firstGram hk (Sᵀ * Sᴴᵀ)).det =
      ∏ m : Fin k, S (Fin.castLE hk m) (Fin.castLE hk m) * conj (S (Fin.castLE hk m) (Fin.castLE hk m)) := by sorry
