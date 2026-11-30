-- Prove2me | Theorems.hex_b0.hex_d1.Thm_GlobalTheory_IdealGlue_app_bijective
-- name    : GlobalTheory.IdealGlue.app_bijective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:13:58.738917+00:00
-- url     : https://prove2.me/theorems/b0d1b4b7-2694-4314-830f-2a61d1d08672
-- title:
--   Ideal Glue: app bijective
-- statement:
--   The Ideal Glue construction uses the app bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealSheafGlueOfOpenImmersions.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealSheafGlueOfOpenImmersions.lean#L15-L26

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

theorem GlobalTheory.IdealGlue.app_bijective {Q X : Scheme.{u}} (f : Q ⟶ X) [IsOpenImmersion f] (W : X.Opens)
    (hW : W ≤ f.opensRange) : Function.Bijective (f.app W).hom := by sorry
