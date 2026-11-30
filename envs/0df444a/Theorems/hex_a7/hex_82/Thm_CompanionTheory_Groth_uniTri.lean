-- Prove2me | Theorems.hex_a7.hex_82.Thm_CompanionTheory_Groth_uniTri
-- name    : CompanionTheory.Groth.uniTri
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:37:45.628135+00:00
-- url     : https://prove2.me/theorems/a78212ce-7ca9-5be8-9728-8df0d3e55bd3
-- title:
--   Groth: uni Tri
-- statement:
--   The Groth construction uses the uni Tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/TriSupportedLe.lean#L178-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/TriSupportedLe.lean#L178-L179

import Mathlib
import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_cd.hex_35.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_TriSupportedLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open CompanionTheory CompanionTheory.Groth

theorem CompanionTheory.Groth.uniTri : UniTri := by sorry
