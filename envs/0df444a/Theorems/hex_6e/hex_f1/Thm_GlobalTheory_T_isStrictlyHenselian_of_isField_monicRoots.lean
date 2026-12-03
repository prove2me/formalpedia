-- Prove2me | Theorems.hex_6e.hex_f1.Thm_GlobalTheory_T_isStrictlyHenselian_of_isField_monicRoots
-- name    : GlobalTheory.T.isStrictlyHenselian_of_isField_monicRoots
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T00:30:36.802664+00:00
-- url     : https://prove2.me/theorems/6ef1f0af-d00d-541e-84a2-7baf4e99b683
-- title:
--   T: is Strictly Henselian of is Field monic Roots
-- statement:
--   The T construction uses the is Strictly Henselian of is Field monic Roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsStrictlyHenselianOfIsFieldMonicRootsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsStrictlyHenselianOfIsFieldMonicRootsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictlyHenselianOfIsFieldMonicRoots
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_68.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictlyHenselianOfIsFieldMonicRootsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isStrictlyHenselian_of_isField_monicRoots : ∀ (T : Type) [CommRing T], IsField T → AIC T → SH T := by sorry
