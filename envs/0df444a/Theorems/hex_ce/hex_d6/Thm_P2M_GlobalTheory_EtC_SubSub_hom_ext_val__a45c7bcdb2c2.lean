-- Prove2me | Theorems.hex_ce.hex_d6.Thm_P2M_GlobalTheory_EtC_SubSub_hom_ext_val__a45c7bcdb2c2
-- name    : P2M_GlobalTheory_EtC_SubSub_hom_ext_val__a45c7bcdb2c2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:15:27.365442+00:00
-- url     : https://prove2.me/theorems/ced64be3-1c82-5b68-9e2d-0a6cc3fb009d
-- title:
--   P2 M Global Theory Et C Sub Sub hom ext val  a45c7bcdb2c2: P2 M Global Theory Et C Sub Sub hom ext val  a45c7bcdb2c2
-- statement:
--   The P2 M Global Theory Et C Sub Sub hom ext val  a45c7bcdb2c2 construction uses the P2 M Global Theory Et C Sub Sub hom ext val  a45c7bcdb2c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceSimplicesOverSubComposite.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceSimplicesOverSubComposite.lean#L7-L9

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

theorem P2M_GlobalTheory_EtC_SubSub_hom_ext_val__a45c7bcdb2c2 {a b : ℕ} (f g : SimplexCategory.mk a ⟶ SimplexCategory.mk b)
    (h : ∀ v : Fin (a + 1), ((f.toOrderHom v : Fin (b + 1)) : ℕ) = (g.toOrderHom v : Fin (b + 1))) : f = g := by sorry

alias «GlobalTheory».«EtC».«SubSub».«hom_ext_val'» := P2M_GlobalTheory_EtC_SubSub_hom_ext_val__a45c7bcdb2c2
