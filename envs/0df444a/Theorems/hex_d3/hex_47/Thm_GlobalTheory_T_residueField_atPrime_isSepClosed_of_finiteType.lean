-- Prove2me | Theorems.hex_d3.hex_47.Thm_GlobalTheory_T_residueField_atPrime_isSepClosed_of_finiteType
-- name    : GlobalTheory.T.residueField_atPrime_isSepClosed_of_finiteType
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:33:45.616596+00:00
-- url     : https://prove2.me/theorems/d34738ef-2d1b-4e50-a440-251bf198b947
-- title:
--   T: residue Field at Prime is Sep Closed of finite Type
-- statement:
--   The T construction uses the residue Field at Prime is Sep Closed of finite Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueFieldAtPrimeIsSepClosedOfFiniteTypeStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueFieldAtPrimeIsSepClosedOfFiniteTypeStatement.lean#L5-L6

import Mathlib
import Definitions.hex_4f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldAtPrimeIsSepClosedOfFiniteType
import Mathlib
import Definitions.hex_cd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldAtPrimeIsSepClosedOfFiniteTypeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.residueField_atPrime_isSepClosed_of_finiteType : ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B] (P : Ideal B) [P.IsMaximal], IsSepClosed (IsLocalRing.ResidueField (Localization.AtPrime P)) := by sorry
