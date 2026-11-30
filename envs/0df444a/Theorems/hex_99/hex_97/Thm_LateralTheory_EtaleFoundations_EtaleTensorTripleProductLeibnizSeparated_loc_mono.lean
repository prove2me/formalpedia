-- Prove2me | Theorems.hex_99.hex_97.Thm_LateralTheory_EtaleFoundations_EtaleTensorTripleProductLeibnizSeparated_loc_mono
-- name    : LateralTheory.EtaleFoundations.EtaleTensorTripleProductLeibnizSeparated.loc_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:25:12.044503+00:00
-- url     : https://prove2.me/theorems/9997838c-52e8-599d-bb4b-7c41833cc26d
-- title:
--   Etale Tensor Triple Product Leibniz Separated: loc mono
-- statement:
--   The Etale Tensor Triple Product Leibniz Separated construction uses the loc mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorTripleProductLeibnizOfSeparated.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorTripleProductLeibnizOfSeparated.lean#L25-L28

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_90.hex_a0.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTripleProductOfFamilyAndLeibniz
import Definitions.hex_80.hex_2c.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTripleProductLeibnizOfSeparated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EtaleTensorTripleProductLeibnizSeparated

theorem LateralTheory.EtaleFoundations.EtaleTensorTripleProductLeibnizSeparated.loc_mono {U : Scheme.{0}} {P Q : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (hP : Loc U P)
    (h : ∀ V g, P V g → Q V g) : Loc U Q := by sorry
