-- Prove2me | Theorems.hex_c2.hex_c5.Thm_GroundTheory_ProfCoh_CyclotomicLayer_degreeMod_eq_one_of_mem_fixingSubgroup
-- name    : GroundTheory.ProfCoh.CyclotomicLayer.degreeMod_eq_one_of_mem_fixingSubgroup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:02.398481+00:00
-- url     : https://prove2.me/theorems/c2c583c7-9789-5fb7-bdae-ff19db8563e7
-- title:
--   Cyclotomic Layer: degree Mod eq one of mem fixing Subgroup
-- statement:
--   The Cyclotomic Layer construction uses the degree Mod eq one of mem fixing Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BrauerSplitLayers.lean#L18-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BrauerSplitLayers.lean#L18-L34

import Mathlib
import Definitions.hex_f9.hex_f0.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees
import Definitions.hex_a9.hex_11.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BrauerSplitLayers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
  FiniteSubfield IsDedekindDomain
open scoped GroundTheory.LocalField.Abstract Pointwise GroundTheory.Global.SemiLocal
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer

theorem GroundTheory.ProfCoh.CyclotomicLayer.degreeMod_eq_one_of_mem_fixingSubgroup (q : Nat.Primes) (a : ℕ) {σ : Gal(ℚ̄/ℚ)}
    (hσ : σ ∈ (rootsOfUnityField ((q : ℕ) ^ (a + unitsLevel (q : ℕ)))).fixingSubgroup) :
    degreeMod (primePowPNat (q : ℕ) a) σ = 1 := by sorry
