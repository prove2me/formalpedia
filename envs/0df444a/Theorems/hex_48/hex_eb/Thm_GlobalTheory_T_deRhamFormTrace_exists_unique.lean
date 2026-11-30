-- Prove2me | Theorems.hex_48.hex_eb.Thm_GlobalTheory_T_deRhamFormTrace_exists_unique
-- name    : GlobalTheory.T.deRhamFormTrace_exists_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:01:17.585597+00:00
-- url     : https://prove2.me/theorems/48eb837e-5b7d-4548-beb1-c135dd70ed4c
-- title:
--   T: de Rham Form Trace exists unique
-- statement:
--   The T construction uses the de Rham Form Trace exists unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamFormTraceExistsUniqueStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamFormTraceExistsUniqueStatement.lean#L7-L8

import Mathlib
import Definitions.hex_25.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamFormTraceExistsUnique
import Mathlib
import Definitions.hex_63.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KaehlerOneFormsToExtensionDeRhamMulSelf
import Definitions.hex_4e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamFormTraceExistsUniqueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.W1 GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.deRhamFormTrace_exists_unique : ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [FiniteDimensional K L], IsTrDR k K L (trDR k K L) ∧ ∀ T, IsTrDR k K L T → T = trDR k K L := by sorry
