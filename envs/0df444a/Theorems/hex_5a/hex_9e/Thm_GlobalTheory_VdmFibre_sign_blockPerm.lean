-- Prove2me | Theorems.hex_5a.hex_9e.Thm_GlobalTheory_VdmFibre_sign_blockPerm
-- name    : GlobalTheory.VdmFibre.sign_blockPerm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:40:38.578775+00:00
-- url     : https://prove2.me/theorems/5a9e09c2-39d8-5c5b-8a6c-4ec6eed02718
-- title:
--   Vdm Fibre: sign block Perm
-- statement:
--   The Vdm Fibre construction uses the sign block Perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L39-L41

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_21.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegFlLamAPowVdmCl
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

theorem GlobalTheory.VdmFibre.sign_blockPerm {N j : ℕ} (h : j ≤ N) (p : Equiv.Perm (Fin j) × Equiv.Perm (Fin (N - j))) :
    Equiv.Perm.sign (blockPerm h p) = Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 := by sorry
