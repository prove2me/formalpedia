-- Prove2me | Theorems.hex_5e.hex_dc.Thm_GlobalTheory_SqTop_Model_auxiliary_prime_ne_type_prime
-- name    : GlobalTheory.SqTop.Model.auxiliary_prime_ne_type_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:22:00.039186+00:00
-- url     : https://prove2.me/theorems/5edcd5de-c647-514e-a7f5-588a73182690
-- title:
--   Model: auxiliary prime ne type prime
-- statement:
--   The Model construction uses the auxiliary prime ne type prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/AuxiliaryPrimeNeTypePrime.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/AuxiliaryPrimeNeTypePrime.lean#L25-L35

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_df.hex_ea.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SetAtOfSizeAt
import Definitions.hex_8b.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyGridDataIff
import Definitions.hex_c8.hex_a1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AuxiliaryPrimeNeTypePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.IndefR Formalism.IndefR.Links IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
open GlobalTheory GlobalTheory.SqTop GlobalTheory.SqTop.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.SqTop.Model.auxiliary_prime_ne_type_prime {large₂ : SizeData₂ D} (h : Rec large₂) (k : Fin 2) : q0 D ≠ D.host.g k := by sorry
