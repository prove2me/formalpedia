-- Prove2me | Theorems.hex_ae.hex_b4.Thm_GlobalTheory_T_finiteIdele_module_exists_rat
-- name    : GlobalTheory.T.finiteIdele_module_exists_rat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:33:49.631458+00:00
-- url     : https://prove2.me/theorems/aeb460ab-6337-537b-8f8b-1509cc9cd0d4
-- title:
--   T: finite Idele module exists rat
-- statement:
--   The T construction uses the finite Idele module exists rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteIdeleModuleExistsRatStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteIdeleModuleExistsRatStatement.lean#L10-L11

import Mathlib
import Definitions.hex_a6.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteIdeleModuleExistsRat
import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_f8.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteIdeleModuleExistsRatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport
open GlobalTheory.ToricTransport (coordIn)
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finiteIdele_module_exists_rat : ∀ {E : Type} [Field E] [NumberField E] (y : (Af E)ˣ), ∃ q : ℚ, modF y = q := by sorry
