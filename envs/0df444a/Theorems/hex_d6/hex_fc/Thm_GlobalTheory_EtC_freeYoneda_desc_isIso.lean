-- Prove2me | Theorems.hex_d6.hex_fc.Thm_GlobalTheory_EtC_freeYoneda_desc_isIso
-- name    : GlobalTheory.EtC.freeYoneda_desc_isIso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:53:51.778497+00:00
-- url     : https://prove2.me/theorems/d6fc4d26-c349-51df-8e80-c5976743fa91
-- title:
--   Et C: free Yoneda desc is Iso
-- statement:
--   The Et C construction uses the free Yoneda desc is Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeEtaleSheafBiprodDescIsIsoOfResBijective.lean#L66-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeEtaleSheafBiprodDescIsIsoOfResBijective.lean#L66-L98

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_0b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeHomSections
import Definitions.hex_3f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleSheafBiprodDescIsIsoOfResBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.freeYoneda_desc_isIso : ∀ (R : Type) [CommRing R] {Y₁ Y₂ X : Scheme.{0}} (f₁ : Y₁ ⟶ X) (f₂ : Y₂ ⟶ X),
    (∀ F : Shv R, Function.Bijective fun s : Sec F X => (Sec.res f₁ s, Sec.res f₂ s)) →
    IsIso (biprod.desc ((free R).map (yoneda.map f₁)) ((free R).map (yoneda.map f₂))) := by sorry
