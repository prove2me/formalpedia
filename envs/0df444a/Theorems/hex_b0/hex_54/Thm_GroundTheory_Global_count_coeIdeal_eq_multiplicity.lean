-- Prove2me | Theorems.hex_b0.hex_54.Thm_GroundTheory_Global_count_coeIdeal_eq_multiplicity
-- name    : GroundTheory.Global.count_coeIdeal_eq_multiplicity
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:08:30.433554+00:00
-- url     : https://prove2.me/theorems/b054ea22-dd1c-506a-8042-7102a9f24c26
-- title:
--   Global: count coe Ideal eq multiplicity
-- statement:
--   The Global construction uses the count coe Ideal eq multiplicity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFinite.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFinite.lean#L16-L21

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology Filter
  MeasureTheory WithZero
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.count_coeIdeal_eq_multiplicity (v : HeightOneSpectrum (𝓞 K)) {𝔪 : Ideal (𝓞 K)}
    (h𝔪 : 𝔪 ≠ ⊥) :
    FractionalIdeal.count K v (𝔪 : FractionalIdeal (𝓞 K)⁰ K) = multiplicity v.asIdeal 𝔪 := by sorry
