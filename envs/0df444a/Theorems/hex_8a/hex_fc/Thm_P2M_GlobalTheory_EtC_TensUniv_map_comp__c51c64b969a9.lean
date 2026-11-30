-- Prove2me | Theorems.hex_8a.hex_fc.Thm_P2M_GlobalTheory_EtC_TensUniv_map_comp__c51c64b969a9
-- name    : P2M_GlobalTheory_EtC_TensUniv_map_comp__c51c64b969a9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:46:10.088133+00:00
-- url     : https://prove2.me/theorems/8afcdeaa-e143-4545-9848-7053f3595e72
-- title:
--   P2 M Global Theory Et C Tens Univ map comp  c51c64b969a9: P2 M Global Theory Et C Tens Univ map comp  c51c64b969a9
-- statement:
--   The P2 M Global Theory Et C Tens Univ map comp  c51c64b969a9 construction uses the P2 M Global Theory Et C Tens Univ map comp  c51c64b969a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTensorUniversalProperty.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTensorUniversalProperty.lean#L47-L48

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_dd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafComplexPairingTensorUniversalPropertyStatement
import Definitions.hex_96.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TensUniv
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_EtC_TensUniv_map_comp__c51c64b969a9 {F G H : Shv R} (φ : F ⟶ G) (ψ : G ⟶ H) {U : Scheme.{0}} (y : Sec F U) :
    Sec.map (φ ≫ ψ) y = Sec.map ψ (Sec.map φ y) := by sorry

alias «GlobalTheory».«EtC».«TensUniv».«map_comp'» := P2M_GlobalTheory_EtC_TensUniv_map_comp__c51c64b969a9
