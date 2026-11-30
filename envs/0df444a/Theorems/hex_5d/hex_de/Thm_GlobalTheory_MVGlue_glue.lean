-- Prove2me | Theorems.hex_5d.hex_de.Thm_GlobalTheory_MVGlue_glue
-- name    : GlobalTheory.MVGlue.glue
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T01:31:58.446339+00:00
-- url     : https://prove2.me/theorems/5ddeebcf-78e2-42a9-aa04-9907ecc3cabb
-- title:
--   MVGlue: glue
-- statement:
--   The MVGlue construction uses the glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MayerVietorisExtendClassCoprimeEtaleExcision.lean#L40-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MayerVietorisExtendClassCoprimeEtaleExcision.lean#L40-L99

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_35.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationPullbackInjective
import Definitions.hex_c8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayCongrModOfIsCoprimeStatement
import Definitions.hex_0c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayMapSpanSingletonDivisibilityDescendsStatement
import Definitions.hex_5c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MayerVietorisExtendClassCoprimeEtaleExcision
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.MVGlue

theorem GlobalTheory.MVGlue.glue : ∀ (q : ℕ) (A C : Type) [CommRing A] [CommRing C] [Algebra A C] (f g : A), IsCoprime f g → IsExcisionNbhd A C g → ∀ (n i : ℤ) (a : Ht q (sp (Localization.Away (f * g))) n i), pull _ (spMap (Localization.awayMap (algebraMap A C) (f * g))) _ _ a = 0 → ∃ b : Ht q (sp (Localization.Away f)) n i, ∀ ρ : Localization.Away f →+* Localization.Away (f * g), ρ.comp (algebraMap A _) = algebraMap A _ → pull _ (spMap ρ) _ _ b = a := by sorry
