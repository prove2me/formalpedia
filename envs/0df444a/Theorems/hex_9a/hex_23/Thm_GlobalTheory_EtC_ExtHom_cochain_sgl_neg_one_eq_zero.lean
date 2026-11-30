-- Prove2me | Theorems.hex_9a.hex_23.Thm_GlobalTheory_EtC_ExtHom_cochain_sgl_neg_one_eq_zero
-- name    : GlobalTheory.EtC.ExtHom.cochain_sgl_neg_one_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:37:34.068647+00:00
-- url     : https://prove2.me/theorems/9a232683-c5ed-5379-8f46-7105b886d252
-- title:
--   Ext Hom: cochain sgl neg one eq zero
-- statement:
--   The Ext Hom construction uses the cochain sgl neg one eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendChainMapAlongQuasiIsoKInjective.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendChainMapAlongQuasiIsoKInjective.lean#L11-L18

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBijectiveOfQuasiIso
import Definitions.hex_18.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendChainMapAlongQuasiIsoKInjective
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ExtHom
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.ExtHom.cochain_sgl_neg_one_eq_zero (F : Shv R) (I : Cx R) [I.IsStrictlyGE 0]
    (β : Cochain (sgl F) I (-1)) : β = 0 := by sorry
