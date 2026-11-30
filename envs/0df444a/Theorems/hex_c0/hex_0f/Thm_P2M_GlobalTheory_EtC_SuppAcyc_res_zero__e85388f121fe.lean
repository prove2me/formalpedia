-- Prove2me | Theorems.hex_c0.hex_0f.Thm_P2M_GlobalTheory_EtC_SuppAcyc_res_zero__e85388f121fe
-- name    : P2M_GlobalTheory_EtC_SuppAcyc_res_zero__e85388f121fe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:30:07.797656+00:00
-- url     : https://prove2.me/theorems/c00fabfc-ba67-57c9-8187-bd3087796687
-- title:
--   P2 M Global Theory Et C Supp Acyc res zero  e85388f121fe: P2 M Global Theory Et C Supp Acyc res zero  e85388f121fe
-- statement:
--   The P2 M Global Theory Et C Supp Acyc res zero  e85388f121fe construction uses the P2 M Global Theory Et C Supp Acyc res zero  e85388f121fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonHypercohomologyOfLocallyExactOnSuppo.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonHypercohomologyOfLocallyExactOnSuppo.lean#L24-L25

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_bb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSuppSub
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafShortComplexExactIffLocallyStatement
import Definitions.hex_29.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackPushforwardFunctorial
import Definitions.hex_08.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNatural
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_f3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonHypercohomologyOfLocallyExactOnSuppo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SuppAcyc
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_EtC_SuppAcyc_res_zero__e85388f121fe {F : Shv R} {V U : Scheme.{0}} (g : V ⟶ U) : Sec.res g (0 : Sec F U) = 0 := by sorry

alias «GlobalTheory».«EtC».«SuppAcyc».«res_zero'» := P2M_GlobalTheory_EtC_SuppAcyc_res_zero__e85388f121fe
