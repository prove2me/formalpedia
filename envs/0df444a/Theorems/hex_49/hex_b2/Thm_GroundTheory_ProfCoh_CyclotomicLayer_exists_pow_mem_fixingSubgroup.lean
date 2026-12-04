-- Prove2me | Theorems.hex_49.hex_b2.Thm_GroundTheory_ProfCoh_CyclotomicLayer_exists_pow_mem_fixingSubgroup
-- name    : GroundTheory.ProfCoh.CyclotomicLayer.exists_pow_mem_fixingSubgroup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:51.605572+00:00
-- url     : https://prove2.me/theorems/49b25487-c61b-5292-acc0-35ab66965300
-- title:
--   Cyclotomic Layer: exists pow mem fixing Subgroup
-- statement:
--   The Cyclotomic Layer construction uses the exists pow mem fixing Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegrees/Decomposition.lean#L107-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegrees/Decomposition.lean#L107-L112

import Mathlib
import Definitions.hex_1e.hex_57.Def_GroundTheory_GlobalFields_CyclotomicCharacters_DegreeDecomposition
import Definitions.hex_56.hex_35.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Layers
import Definitions.hex_78.hex_85.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Decomposition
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
open scoped GroundTheory.LocalField.Abstract Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer

theorem GroundTheory.ProfCoh.CyclotomicLayer.exists_pow_mem_fixingSubgroup (K : FiniteSubfield) :
    ∃ c ≠ 0, ∀ σ : Gal(ℚ̄/ℚ), σ ^ c ∈ K.1.fixingSubgroup := by sorry
