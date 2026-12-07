-- Prove2me | Theorems.hex_54.hex_12.Thm_GlobalTheory_Cartier_CartierDiv_eq_of_sections_eq
-- name    : GlobalTheory.Cartier.CartierDiv.eq_of_sections_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:14:36.565837+00:00
-- url     : https://prove2.me/theorems/54129d8c-5706-5ae8-8ada-c8a53be74f2a
-- title:
--   Cartier Div: eq of sections eq
-- statement:
--   The Cartier Div construction uses the eq of sections eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorEqOfSectionsEq.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorEqOfSectionsEq.lean#L25-L35

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsLocallyGeneratedAffineStatement
import Definitions.hex_a3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorEqOfSectionsEq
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
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv

theorem GlobalTheory.Cartier.CartierDiv.eq_of_sections_eq : ∀ (X : Scheme.{0}) [IsIntegral X] [IsAffine X] (D E : CartierDiv X),
    D.sections = E.sections → D = E := by sorry
