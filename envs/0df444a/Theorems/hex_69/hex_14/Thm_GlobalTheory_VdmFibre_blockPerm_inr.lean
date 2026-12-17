-- Prove2me | Theorems.hex_69.hex_14.Thm_GlobalTheory_VdmFibre_blockPerm_inr
-- name    : GlobalTheory.VdmFibre.blockPerm_inr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:38:10.526692+00:00
-- url     : https://prove2.me/theorems/691493c4-fa19-593a-8bc3-2ed11d07c04b
-- title:
--   Vdm Fibre: block Perm inr
-- statement:
--   The Vdm Fibre construction uses the block Perm inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L28-L30

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_21.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegFlLamAPowVdmCl
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.CovTestDR
noncomputable section
open GlobalTheory GlobalTheory.VdmFibre

theorem GlobalTheory.VdmFibre.blockPerm_inr {N j : ℕ} (h : j ≤ N) (p : Equiv.Perm (Fin j) × Equiv.Perm (Fin (N - j))) (b : Fin (N - j)) :
    blockPerm h p (blockEquiv h (Sum.inr b)) = blockEquiv h (Sum.inr (p.2 b)) := by sorry
