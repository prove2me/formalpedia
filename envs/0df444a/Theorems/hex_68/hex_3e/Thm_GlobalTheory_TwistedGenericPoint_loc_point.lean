-- Prove2me | Theorems.hex_68.hex_3e.Thm_GlobalTheory_TwistedGenericPoint_loc_point
-- name    : GlobalTheory.TwistedGenericPoint.loc_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T23:46:15.441885+00:00
-- url     : https://prove2.me/theorems/683e6b7f-6306-582a-8940-ad6cd0152315
-- title:
--   Twisted Generic Point: loc point
-- statement:
--   The Twisted Generic Point construction uses the loc point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistIsFreeRankOneOnGeneratorSection.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistIsFreeRankOneOnGeneratorSection.lean#L10-L16

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_ba.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistIsFreeRankOneOnGeneratorSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.TwistedGenericPoint

theorem GlobalTheory.TwistedGenericPoint.loc_point {U : Scheme.{0}} {P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (h : Loc U P) (u : U) :
    ∃ (V : Scheme.{0}) (j : V ⟶ U) (v : V), Etale j ∧ j v = u ∧ P V j := by sorry
