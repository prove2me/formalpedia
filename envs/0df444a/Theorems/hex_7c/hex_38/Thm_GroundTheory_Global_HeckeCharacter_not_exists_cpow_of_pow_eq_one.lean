-- Prove2me | Theorems.hex_7c.hex_38.Thm_GroundTheory_Global_HeckeCharacter_not_exists_cpow_of_pow_eq_one
-- name    : GroundTheory.Global.HeckeCharacter.not_exists_cpow_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:09:57.617543+00:00
-- url     : https://prove2.me/theorems/7c38da5c-7daa-57a9-a814-1a0d09a69de5
-- title:
--   Hecke Character: not exists cpow of pow eq one
-- statement:
--   The Hecke Character construction uses the not exists cpow of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/PrimeSumBounded.lean#L211-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/PrimeSumBounded.lean#L211-L234

import Mathlib
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_5f.hex_dc.Def_GroundTheory_GlobalFields_TateThesis_PrimeSumBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Complex Topology Filter Set
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.not_exists_cpow_of_pow_eq_one {n : ℕ} (hn : n ≠ 0) (hχn : χ ^ n = 1) (hχ : χ ≠ 1) :
    ¬ ∃ τ : ℝ, ∀ x : IdeleGroup K,
      (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I) := by sorry
