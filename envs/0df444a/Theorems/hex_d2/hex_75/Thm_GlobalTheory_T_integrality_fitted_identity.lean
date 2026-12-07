-- Prove2me | Theorems.hex_d2.hex_75.Thm_GlobalTheory_T_integrality_fitted_identity
-- name    : GlobalTheory.T.integrality_fitted_identity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:16:56.005273+00:00
-- url     : https://prove2.me/theorems/d275c927-5df6-5edd-a21c-e481352151c7
-- title:
--   T: integrality fitted identity
-- statement:
--   The T construction uses the integrality fitted identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralityFittedIdentityStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralityFittedIdentityStatement.lean#L10-L11

import Mathlib
import Definitions.hex_33.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralityFittedIdentity
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_31.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralityFittedIdentityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SqTop
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integrality_fitted_identity : SetAt → (Closed FamHyp fun Fm _ => EvPt Fm fun x _ i _ => |(Fm.L x i).logDerivativeAtOne| ≤ (Fm.L x i).sc.x ^ (Fm.L x i).sc.eps) → BotSmall → BotNe → GlobalTheory.BigTop.Fun.Int @Comparison₂ := by sorry
