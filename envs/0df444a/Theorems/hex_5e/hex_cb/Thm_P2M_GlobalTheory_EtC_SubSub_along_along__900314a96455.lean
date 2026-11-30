-- Prove2me | Theorems.hex_5e.hex_cb.Thm_P2M_GlobalTheory_EtC_SubSub_along_along__900314a96455
-- name    : P2M_GlobalTheory_EtC_SubSub_along_along__900314a96455
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:15:26.858369+00:00
-- url     : https://prove2.me/theorems/5ecbb9fe-27fc-5e90-95c8-ace7696025d7
-- title:
--   P2 M Global Theory Et C Sub Sub along along  900314a96455: P2 M Global Theory Et C Sub Sub along along  900314a96455
-- statement:
--   The P2 M Global Theory Et C Sub Sub along along  900314a96455 construction uses the P2 M Global Theory Et C Sub Sub along along  900314a96455 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceSimplicesOverSubComposite.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceSimplicesOverSubComposite.lean#L11-L15

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceSimplicesOverSubComposite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SubSub

theorem P2M_GlobalTheory_EtC_SubSub_along_along__900314a96455 {E : Spc} {U : Scheme.{0}} {N p r : ℕ} (x : Sx E N U) (a : SimplexCategory.mk p ⟶ SimplexCategory.mk N)
    (b : SimplexCategory.mk r ⟶ SimplexCategory.mk p) : (x.along a).along b = x.along (b ≫ a) := by sorry

alias «GlobalTheory».«EtC».«SubSub».«along_along'» := P2M_GlobalTheory_EtC_SubSub_along_along__900314a96455
