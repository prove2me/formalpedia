-- Prove2me | Theorems.hex_96.hex_09.Thm_GlobalTheory_AdelicUnitaryTop_properSpace_adicCompletion
-- name    : GlobalTheory.AdelicUnitaryTop.properSpace_adicCompletion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:17:30.894087+00:00
-- url     : https://prove2.me/theorems/96098e1b-59c2-58d1-8253-a65945b730e6
-- title:
--   Adelic Unitary Top: proper Space adic Completion
-- statement:
--   The Adelic Unitary Top construction uses the proper Space adic Completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/LcscAdelicUnitaryGroup.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/LcscAdelicUnitaryGroup.lean#L40-L45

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

theorem GlobalTheory.AdelicUnitaryTop.properSpace_adicCompletion (v : HeightOneSpectrum (𝓞 F)) :
    ProperSpace (v.adicCompletion F) := by sorry
