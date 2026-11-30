-- Prove2me | Theorems.hex_51.hex_81.Thm_P2M_GlobalTheory_KZ_SiegelMem_act_one__69a0ed5ea8cb
-- name    : P2M_GlobalTheory_KZ_SiegelMem_act_one__69a0ed5ea8cb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:07:09.522798+00:00
-- url     : https://prove2.me/theorems/51817270-5e1b-4b5c-9847-5dfa35982460
-- title:
--   P2 M Global Theory KZ Siegel Mem act one  69a0ed5ea8cb: P2 M Global Theory KZ Siegel Mem act one  69a0ed5ea8cb
-- statement:
--   The P2 M Global Theory KZ Siegel Mem act one  69a0ed5ea8cb construction uses the P2 M Global Theory KZ Siegel Mem act one  69a0ed5ea8cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitInTowerAnEqSiegelUnitOnComplex.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitInTowerAnEqSiegelUnitOnComplex.lean#L49-L50

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionHolomorphic
import Definitions.hex_c2.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionTransformationStatement
import Definitions.hex_5f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVectorStatement
import Definitions.hex_a2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegralStatement
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.KZ GlobalTheory.Sieg
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.SiegelMem

theorem P2M_GlobalTheory_KZ_SiegelMem_act_one__69a0ed5ea8cb (x : Fin 2 → ℚ) (γ : SL(2, ℤ)) : act x γ 1 = x 0 * (γ 0 1 : ℚ) + x 1 * (γ 1 1 : ℚ) := by sorry

alias «GlobalTheory».«KZ».«SiegelMem».«act_one'» := P2M_GlobalTheory_KZ_SiegelMem_act_one__69a0ed5ea8cb
