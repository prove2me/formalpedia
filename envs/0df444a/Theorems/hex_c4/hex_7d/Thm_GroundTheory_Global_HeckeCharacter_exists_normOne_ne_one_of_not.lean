-- Prove2me | Theorems.hex_c4.hex_7d.Thm_GroundTheory_Global_HeckeCharacter_exists_normOne_ne_one_of_not
-- name    : GroundTheory.Global.HeckeCharacter.exists_normOne_ne_one_of_not
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:34.69472+00:00
-- url     : https://prove2.me/theorems/c47d9ff4-6f71-53dc-9fc7-77a6d7ab9b70
-- title:
--   Hecke Character: exists norm One ne one of not
-- statement:
--   The Hecke Character construction uses the exists norm One ne one of not property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheorem.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheorem.lean#L19-L25

import Mathlib
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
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
open scoped NumberField.AdeleRing ComplexConjugate Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.exists_normOne_ne_one_of_not
    (hχ : ¬ ∃ τ : ℝ, ∀ x : IdeleGroup K,
      (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I)) :
    ∃ v : normOneSubgroup K, χ.toIdele (v : IdeleGroup K) ≠ 1 := by sorry
