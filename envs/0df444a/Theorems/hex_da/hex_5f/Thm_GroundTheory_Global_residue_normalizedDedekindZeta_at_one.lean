-- Prove2me | Theorems.hex_da.hex_5f.Thm_GroundTheory_Global_residue_normalizedDedekindZeta_at_one
-- name    : GroundTheory.Global.residue_normalizedDedekindZeta_at_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:29:52.818374+00:00
-- url     : https://prove2.me/theorems/da5f4a84-ba2c-5faa-9bb1-94597a7b5c75
-- title:
--   Global: residue normalized Dedekind Zeta at one
-- statement:
--   The Global construction uses the residue normalized Dedekind Zeta at one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindContinuation.lean#L107-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindContinuation.lean#L107-L117

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open HeckeCharacter
variable (K)

theorem GroundTheory.Global.residue_normalizedDedekindZeta_at_one :
    Tendsto (fun s ↦ (s - 1) * normalizedDedekindZeta K s) (𝓝[≠] 1)
      (𝓝 (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-((1 : ℂ) / 2)) *
        (Gammaℝ 1 ^ nrRealPlaces K * Gammaℂ 1 ^ nrComplexPlaces K)⁻¹ *
        ((1 : HeckeCharacter K).rootNumber *
        (((normOneClassMeasure K univ).toReal : ℂ) * ((π : ℂ) ^ nrComplexPlaces K)⁻¹)))) := by sorry
