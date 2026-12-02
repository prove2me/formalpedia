-- Prove2me | Theorems.hex_4e.hex_09.Thm_GlobalTheory_EtC_ConerveNerve_cmp_base
-- name    : GlobalTheory.EtC.ConerveNerve.cmp_base
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:25:01.549569+00:00
-- url     : https://prove2.me/theorems/4e09744d-8eb7-5d9c-9ed3-2091192ac8a9
-- title:
--   Conerve Nerve: cmp base
-- statement:
--   The Conerve Nerve construction uses the cmp base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechConerveMapEqCechNerveOfPreservesWidePushouts.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechConerveMapEqCechNerveOfPreservesWidePushouts.lean#L21-L22

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_90.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechConerveMapEqCechNerveOfPreservesWidePushouts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ConerveNerve
variable {T : Type 1} [Category.{0} T] (Ψ : T ⥤ PShᵒᵖ) {U V : T} (g : U ⟶ V) (J : Type) [HasWidePushout U (fun _ : J => V) (fun _ => g)]

theorem GlobalTheory.EtC.ConerveNerve.cmp_base : cmp Ψ g J ≫ WidePullback.base _ = (Ψ.map (WidePushout.head _)).unop := by sorry
