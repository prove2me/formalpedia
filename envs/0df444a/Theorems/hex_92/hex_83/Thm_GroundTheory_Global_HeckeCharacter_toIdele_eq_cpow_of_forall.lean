-- Prove2me | Theorems.hex_92.hex_83.Thm_GroundTheory_Global_HeckeCharacter_toIdele_eq_cpow_of_forall
-- name    : GroundTheory.Global.HeckeCharacter.toIdele_eq_cpow_of_forall
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:47.321576+00:00
-- url     : https://prove2.me/theorems/92838e9c-a61e-5db6-bd63-5d7e7ffb917e
-- title:
--   Hecke Character: to Idele eq cpow of forall
-- statement:
--   The Hecke Character construction uses the to Idele eq cpow of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Nonvanishing.lean#L180-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Nonvanishing.lean#L180-L191

import Mathlib
import Definitions.hex_1d.hex_20.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingLandau
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Complex Topology Filter Asymptotics
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.toIdele_eq_cpow_of_forall (t : ℝ)
    (hχ : ∀ x : IdeleGroup K,
      (χ.toIdele x : ℂ) * ((ideleModule K x : ℝ) : ℂ) ^ ((t : ℂ) * I) = 1)
    (x : IdeleGroup K) :
    (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ (((-t : ℝ) : ℂ) * I) := by sorry
