-- Prove2me | Theorems.hex_4b.hex_60.Thm_GlobalTheory_T_root_substitution_lambda
-- name    : GlobalTheory.T.root_substitution_lambda
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:08:50.932778+00:00
-- url     : https://prove2.me/theorems/4b601a4b-b878-559d-966e-a13f839da421
-- title:
--   T: root substitution lambda
-- statement:
--   The T construction uses the root substitution lambda property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSubstitutionLambdaStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSubstitutionLambdaStatement.lean#L8-L9

import Mathlib
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionLambda
import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_6f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionLambdaStatement
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.root_substitution_lambda : ∀ (D : D7) (O : Setup D), aeval (GlobalTheory.RelabDR.rootSub O) (lamA D.what₂.Tau O.N O.j) = -∑ z, X z := by sorry
