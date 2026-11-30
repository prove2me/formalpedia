-- Prove2me | Theorems.hex_b7.hex_1e.Thm_LateralTheory_EtaleFoundations_BasicPf_lin
-- name    : LateralTheory.EtaleFoundations.BasicPf.lin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:44:30.983239+00:00
-- url     : https://prove2.me/theorems/b71e2e8f-e2f6-5cf3-bf7d-3ec8d1576140
-- title:
--   Basic Pf: lin
-- statement:
--   The Basic Pf construction uses the lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialCochainEvaluationPrecompSpaceMap.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialCochainEvaluationPrecompSpaceMap.lean#L36-L39

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_c7.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainExistsFromNaturalSections
import Definitions.hex_d0.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainEvaluationPrecompSpaceMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.BasicPf
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.BasicPf.lin : EtaleSimplicialCochainEvaluationAdditive := by sorry
