-- Prove2me | Theorems.hex_67.hex_bb.Thm_GlobalTheory_WhitBump_FinBump_psiFin_add
-- name    : GlobalTheory.WhitBump.FinBump.psiFin_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:58:32.211499+00:00
-- url     : https://prove2.me/theorems/67bb261d-ca04-5cf7-ac0b-289399f51ad8
-- title:
--   Fin Bump: psi Fin add
-- statement:
--   The Fin Bump construction uses the psi Fin add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerBumpFiniteFactorProperties.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerBumpFiniteFactorProperties.lean#L10-L11

import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_5a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnipotentMemUpperUnipotent
import Definitions.hex_a0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerBumpFiniteFactorProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
open GlobalTheory GlobalTheory.WhitBump GlobalTheory.WhitBump.FinBump
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}

theorem GlobalTheory.WhitBump.FinBump.psiFin_add (a b : Af E) : psiFin (a + b) = psiFin a * psiFin b := by sorry
