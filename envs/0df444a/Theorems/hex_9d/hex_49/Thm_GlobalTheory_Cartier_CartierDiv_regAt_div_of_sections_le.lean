-- Prove2me | Theorems.hex_9d.hex_49.Thm_GlobalTheory_Cartier_CartierDiv_regAt_div_of_sections_le
-- name    : GlobalTheory.Cartier.CartierDiv.regAt_div_of_sections_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:15:37.424856+00:00
-- url     : https://prove2.me/theorems/9d494e3a-10bf-5da9-9850-a727586770eb
-- title:
--   Cartier Div: reg At div of sections le
-- statement:
--   The Cartier Div construction uses the reg At div of sections le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorEqOfSectionsEq.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorEqOfSectionsEq.lean#L8-L23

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

theorem GlobalTheory.Cartier.CartierDiv.regAt_div_of_sections_le {X : Scheme.{0}} [IsIntegral X] [IsAffine X] {D E : CartierDiv X}
    (hle : D.sections ≤ E.sections) {x : X} {g g' : X.functionFieldˣ}
    (hD : D.IsEqn x g) (hE : E.IsEqn x g') :
    RegAt x ((g' : X.functionField) / g) := by sorry
