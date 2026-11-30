-- Prove2me | Theorems.hex_68.hex_95.Thm_GlobalTheory_EtC_HomInj_hom_free_injective
-- name    : GlobalTheory.EtC.HomInj.hom_free_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:16:56.577165+00:00
-- url     : https://prove2.me/theorems/6895a162-cd59-5cdb-a9bc-ed8b10c281ed
-- title:
--   Hom Inj: hom free injective
-- statement:
--   The Hom Inj construction uses the hom free injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModuleInjectiveHomFreeEtaleSheafInjective.lean#L72-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModuleInjectiveHomFreeEtaleSheafInjective.lean#L72-L115

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_38.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleInjectiveHomFreeEtaleSheafInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.HomInj

theorem GlobalTheory.EtC.HomInj.hom_free_injective (R : Type) [CommRing R] (J : Shv R) [Injective J] (P : PSh) :
    Module.Injective (ULift.{1} R) ((free R).obj P ⟶ J) := by sorry
