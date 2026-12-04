-- Prove2me | Theorems.hex_d3.hex_58.Thm_GroundTheory_ProfCoh_CyclotomicLayer_exists_unit_modCharacter
-- name    : GroundTheory.ProfCoh.CyclotomicLayer.exists_unit_modCharacter
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:27.343064+00:00
-- url     : https://prove2.me/theorems/d3582a9e-5385-5165-ad5d-cf2ff8eb6582
-- title:
--   Cyclotomic Layer: exists unit mod Character
-- statement:
--   The Cyclotomic Layer construction uses the exists unit mod Character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegrees/Decomposition.lean#L38-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegrees/Decomposition.lean#L38-L65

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

theorem GroundTheory.ProfCoh.CyclotomicLayer.exists_unit_modCharacter (q : Nat.Primes) (p : ℕ) [hp : Fact p.Prime] :
    ∃ u : ℤ_[q]ˣ, padicUnitsLog q u ≠ 1 ∧
      ∀ (P : Ideal (𝓞 ℚ̄)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] (N : ℕ), 0 < N →
        ∃ σ ∈ MulAction.stabilizer Gal(ℚ̄/ℚ) P, modCharacter ((q : ℕ) ^ N) σ = redUnits q N u := by sorry
