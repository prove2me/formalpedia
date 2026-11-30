-- Prove2me | Theorems.hex_96.hex_35.Thm_GlobalTheory_EtC_KInjPull_cls_eq_zero_of_acyclic
-- name    : GlobalTheory.EtC.KInjPull.cls_eq_zero_of_acyclic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:55:02.064118+00:00
-- url     : https://prove2.me/theorems/96355fda-005a-5f93-a3b7-98991b794aed
-- title:
--   KInj Pull: cls eq zero of acyclic
-- statement:
--   The KInj Pull construction uses the cls eq zero of acyclic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HypercohomologyPullbackBijectiveOfQuasiIso.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HypercohomologyPullbackBijectiveOfQuasiIso.lean#L12-L23

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_e0.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeSeqExact
import Definitions.hex_d7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafComplexMappingConeAcyclicOfQuasiIso
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBijectiveOfQuasiIso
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KInjPull
variable {C : Type*} [Category C] [Abelian C]

theorem GlobalTheory.EtC.KInjPull.cls_eq_zero_of_acyclic {A I : CochainComplex C ℤ} (hA : A.Acyclic) [I.IsKInjective] {n : ℤ}
    (z : Cocycle A I n) : CohomologyClass.mk z = 0 := by sorry
