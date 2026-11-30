-- Prove2me | Theorems.hex_8c.hex_25.Thm_GlobalTheory_IdealGlue_ideal_transfer
-- name    : GlobalTheory.IdealGlue.ideal_transfer
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:17:29.471466+00:00
-- url     : https://prove2.me/theorems/8c25c617-4349-481e-96cc-c2b8860ba8ae
-- title:
--   Ideal Glue: ideal transfer
-- statement:
--   The Ideal Glue construction uses the ideal transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealSheafGlueOfOpenImmersions.lean#L73-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealSheafGlueOfOpenImmersions.lean#L73-L82

import Mathlib
import Definitions.hex_3d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafGlueOfOpenImmersions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
open GlobalTheory GlobalTheory.IdealGlue

theorem GlobalTheory.IdealGlue.ideal_transfer {A A' B B' : CommRingCat.{u}} (φ : A ⟶ B) (φ' : A' ⟶ B') (ρ : A ⟶ A')
    (ρ' : B ⟶ B') (hc : ρ ≫ φ' = φ ≫ ρ') (hb : Function.Bijective φ.hom)
    (hb' : Function.Bijective φ'.hom) (𝔞 : Ideal B) :
    (𝔞.comap φ.hom).map ρ.hom = (𝔞.map ρ'.hom).comap φ'.hom := by sorry
