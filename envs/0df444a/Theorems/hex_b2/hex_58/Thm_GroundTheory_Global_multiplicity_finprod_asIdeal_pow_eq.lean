-- Prove2me | Theorems.hex_b2.hex_58.Thm_GroundTheory_Global_multiplicity_finprod_asIdeal_pow_eq
-- name    : GroundTheory.Global.multiplicity_finprod_asIdeal_pow_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:47:43.32245+00:00
-- url     : https://prove2.me/theorems/b258151d-4aea-5ac7-8e94-c4af05fc8600
-- title:
--   Global: multiplicity finprod as Ideal pow eq
-- statement:
--   The Global construction uses the multiplicity finprod as Ideal pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/ConductorLocal.lean#L44-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/ConductorLocal.lean#L44-L83

import Mathlib
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_23.hex_d0.Def_GroundTheory_GlobalFields_TateThesis_LocalConductor
import Definitions.hex_58.hex_a9.Def_GroundTheory_GlobalFields_TateThesis_ConductorIdeal
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup SemiLocal WithZero Function Topology Filter
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.multiplicity_finprod_asIdeal_pow_eq {a : HeightOneSpectrum (𝓞 K) → ℕ}
    (ha : (support a).Finite) (v : HeightOneSpectrum (𝓞 K)) :
    multiplicity v.asIdeal (∏ᶠ w, w.asIdeal ^ a w) = a v := by sorry
