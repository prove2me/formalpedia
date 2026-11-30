-- Prove2me | Theorems.hex_67.hex_d6.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_infiniteAdeleRing_of_numberField_field
-- name    : GlobalTheory.AdelicUnitaryTop.t2Space_infiniteAdeleRing_of_numberField_field
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:17:27.667624+00:00
-- url     : https://prove2.me/theorems/67d6aed3-9166-5ea8-82fa-e3cacbdcece5
-- title:
--   Adelic Unitary Top: t2 Space infinite Adele Ring of number Field field
-- statement:
--   The Adelic Unitary Top construction uses the t2 Space infinite Adele Ring of number Field field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/LcscAdelicUnitaryGroup.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/LcscAdelicUnitaryGroup.lean#L88-L89

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_79.hex_36.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjInvariantCharacterMem
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Topology Filter
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.AdelicUnitaryTop
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.AdelicUnitaryTop.t2Space_infiniteAdeleRing_of_numberField_field : T2Space (InfiniteAdeleRing F) := by sorry
