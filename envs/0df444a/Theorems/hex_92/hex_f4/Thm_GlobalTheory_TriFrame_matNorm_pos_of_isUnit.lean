-- Prove2me | Theorems.hex_92.hex_f4.Thm_GlobalTheory_TriFrame_matNorm_pos_of_isUnit
-- name    : GlobalTheory.TriFrame.matNorm_pos_of_isUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:17:44.415212+00:00
-- url     : https://prove2.me/theorems/92f415ad-1820-5ff0-b043-68fc731e333d
-- title:
--   Tri Frame: mat Norm pos of is Unit
-- statement:
--   The Tri Frame construction uses the mat Norm pos of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixRowNormPosOfUnit.lean#L11-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixRowNormPosOfUnit.lean#L11-L36

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_e2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowNormPosOfUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.Vert GlobalTheory.TriFrame GlobalTheory.FlagCell
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.TriFrame

theorem GlobalTheory.TriFrame.matNorm_pos_of_isUnit (C : Type) [NontriviallyNormedField C] (r : ℕ) (M : Matrix (Fin r) (Fin r) C)
    (hM : IsUnit M) (i : Fin r) : 0 < matNorm M i := by sorry
