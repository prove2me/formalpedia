-- Prove2me | Theorems.hex_8a.hex_b5.Thm_P2M_GlobalTheory_BCT_StTwTens_finsum_prod_mul__49c504b97724
-- name    : P2M_GlobalTheory_BCT_StTwTens_finsum_prod_mul__49c504b97724
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:47:31.944294+00:00
-- url     : https://prove2.me/theorems/8ab5ac93-8d64-5e59-a1a9-090aade433bd
-- title:
--   P2 M Global Theory BCT St Tw Tens finsum prod mul  49c504b97724: P2 M Global Theory BCT St Tw Tens finsum prod mul  49c504b97724
-- statement:
--   The P2 M Global Theory BCT St Tw Tens finsum prod mul  49c504b97724 construction uses the P2 M Global Theory BCT St Tw Tens finsum prod mul  49c504b97724 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableTwistedOrbitalProduct.lean#L17-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableTwistedOrbitalProduct.lean#L17-L41

import Mathlib
import Definitions.hex_d3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLevelFamilyIff
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLInvolutive
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_3a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open scoped Classical TensorProduct
open GlobalTheory.BCT
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.StTwTens

theorem P2M_GlobalTheory_BCT_StTwTens_finsum_prod_mul__49c504b97724 {α β : Type} (u : α → ℂ) (v : β → ℂ) :
    ∑ᶠ z : α × β, u z.1 * v z.2 = (∑ᶠ a, u a) * ∑ᶠ b, v b := by sorry

alias «GlobalTheory».«BCT».«StTwTens».«finsum_prod_mul'» := P2M_GlobalTheory_BCT_StTwTens_finsum_prod_mul__49c504b97724
