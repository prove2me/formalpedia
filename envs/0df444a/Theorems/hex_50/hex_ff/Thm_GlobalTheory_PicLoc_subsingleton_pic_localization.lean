-- Prove2me | Theorems.hex_50.hex_ff.Thm_GlobalTheory_PicLoc_subsingleton_pic_localization
-- name    : GlobalTheory.PicLoc.subsingleton_pic_localization
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:16:29.924669+00:00
-- url     : https://prove2.me/theorems/50ffe310-0eca-5319-aba1-bcf53e2a27e2
-- title:
--   Pic Loc: subsingleton pic localization
-- statement:
--   The Pic Loc construction uses the subsingleton pic localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonPicEtaleLocalizationUnitsModulo.lean#L74-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonPicEtaleLocalizationUnitsModulo.lean#L74-L92

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_e3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonPicEtaleLocalizationUnitsModulo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.PicLoc

theorem GlobalTheory.PicLoc.subsingleton_pic_localization : ∀ (B : Type) [CommRing B] [IsDedekindDomain B] (f : B) (A' : Type) [CommRing A'] [Algebra B A'] [Algebra.Etale B A'], Subsingleton (CommRing.Pic (Localization (Algebra.algebraMapSubmonoid A' ((IsUnit.submonoid (B ⧸ Ideal.span {f})).comap (Ideal.Quotient.mk (Ideal.span {f})).toMonoidHom ⊔ Submonoid.powers f)))) := by sorry
