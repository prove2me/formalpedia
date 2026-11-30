-- Prove2me | Theorems.hex_71.hex_b1.Thm_GlobalTheory_FN_mdifferentiable_DD
-- name    : GlobalTheory.FN.mdifferentiable_DD
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:55:21.497348+00:00
-- url     : https://prove2.me/theorems/71b1875c-9fc3-5a42-91f9-9e5a68d5577b
-- title:
--   FN: mdifferentiable DD
-- statement:
--   The FN construction uses the mdifferentiable DD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasSomeLevelOverOfIntegralInvariant.lean#L39-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasSomeLevelOverOfIntegralInvariant.lean#L39-L39

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_9d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QExpansionCoeffsInSubringRingClosed
import Definitions.hex_e6.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinDeltaQExpansionIntegrality
import Definitions.hex_3e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GammaLeOfDvdStatement
import Definitions.hex_8b.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionAllCoeffsRangeOfMonicRootStatement
import Definitions.hex_cb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSomeLevelOverOfIntegralInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.FN

theorem GlobalTheory.FN.mdifferentiable_DD : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) DD := by sorry
