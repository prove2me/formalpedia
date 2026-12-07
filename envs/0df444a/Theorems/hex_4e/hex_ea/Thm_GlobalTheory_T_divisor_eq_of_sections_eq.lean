-- Prove2me | Theorems.hex_4e.hex_ea.Thm_GlobalTheory_T_divisor_eq_of_sections_eq
-- name    : GlobalTheory.T.divisor_eq_of_sections_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:03:56.605749+00:00
-- url     : https://prove2.me/theorems/4eea227b-13db-5f7d-bc17-ba0e06a9cc89
-- title:
--   T: divisor eq of sections eq
-- statement:
--   The T construction uses the divisor eq of sections eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorEqOfSectionsEqStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorEqOfSectionsEqStatement.lean#L8-L10

import Mathlib
import Definitions.hex_a3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorEqOfSectionsEq
import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_34.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorEqOfSectionsEqStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.divisor_eq_of_sections_eq : ∀ (X : Scheme.{0}) [IsIntegral X] [IsAffine X] (D E : CartierDiv X),
    D.sections = E.sections → D = E := by sorry
