-- Prove2me | Theorems.hex_be.hex_58.Thm_P2M_GlobalTheory_T_exists_unit_pow_normV_sub_one__7604cc2e0a66
-- name    : P2M_GlobalTheory_T_exists_unit_pow_normV_sub_one__7604cc2e0a66
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:05:39.956568+00:00
-- url     : https://prove2.me/theorems/be58e34b-ae31-4ca1-8cc7-7b833f6c88b7
-- title:
--   P2 M Global Theory T exists unit pow norm V sub one  7604cc2e0a66: P2 M Global Theory T exists unit pow norm V sub one  7604cc2e0a66
-- statement:
--   The P2 M Global Theory T exists unit pow norm V sub one  7604cc2e0a66 construction uses the P2 M Global Theory T exists unit pow norm V sub one  7604cc2e0a66 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitPowNormVSubOneStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitPowNormVSubOneStatement.lean#L7-L10

import Mathlib
import Definitions.hex_07.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitPowNormVSubOne
import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_e8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitPowNormVSubOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_unit_pow_normV_sub_one__7604cc2e0a66 : ∀ (E : Type) [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)) (y : (v.adicCompletion E)ˣ),
    Valued.v ((y : v.adicCompletion E) - 1) < 1 →
    ∃ z : (v.adicCompletion E)ˣ, Valued.v (z : v.adicCompletion E) = 1 ∧ z ^ (normV v - 1) = y := by sorry

alias «GlobalTheory».«T».«exists_unit_pow_normV_sub_one'» := P2M_GlobalTheory_T_exists_unit_pow_normV_sub_one__7604cc2e0a66
