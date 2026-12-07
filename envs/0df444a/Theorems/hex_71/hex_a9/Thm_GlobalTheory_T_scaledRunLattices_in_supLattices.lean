-- Prove2me | Theorems.hex_71.hex_a9.Thm_GlobalTheory_T_scaledRunLattices_in_supLattices
-- name    : GlobalTheory.T.scaledRunLattices_in_supLattices
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:58:11.404173+00:00
-- url     : https://prove2.me/theorems/71a9bf27-08db-5417-aa58-efa1159e37f4
-- title:
--   T: scaled Run Lattices in sup Lattices
-- statement:
--   The T construction uses the scaled Run Lattices in sup Lattices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ScaledRunLatticesInSupLatticesProofStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ScaledRunLatticesInSupLatticesProofStatement.lean#L6-L7

import Mathlib
import Definitions.hex_33.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledRunLatticesInSupLatticesProof
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_63.hex_61.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledRunLatticesInSupLatticesProofStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj GlobalTheory.PtTie GlobalTheory.PlaceTop
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.scaledRunLattices_in_supLattices : ScaledLatticesInSupLattices := by sorry
