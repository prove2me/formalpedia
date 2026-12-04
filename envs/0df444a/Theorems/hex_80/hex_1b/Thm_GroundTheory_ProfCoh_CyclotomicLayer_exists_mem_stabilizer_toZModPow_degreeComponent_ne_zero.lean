-- Prove2me | Theorems.hex_80.hex_1b.Thm_GroundTheory_ProfCoh_CyclotomicLayer_exists_mem_stabilizer_toZModPow_degreeComponent_ne_zero
-- name    : GroundTheory.ProfCoh.CyclotomicLayer.exists_mem_stabilizer_toZModPow_degreeComponent_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:48:46.320465+00:00
-- url     : https://prove2.me/theorems/801bb552-ec70-5d7f-9ef0-b751972c804c
-- title:
--   Cyclotomic Layer: exists mem stabilizer to ZMod Pow degree Component ne zero
-- statement:
--   The Cyclotomic Layer construction uses the exists mem stabilizer to ZMod Pow degree Component ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegrees/Decomposition.lean#L127-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegrees/Decomposition.lean#L127-L138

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
variable {K : FiniteSubfield} (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.1))

theorem GroundTheory.ProfCoh.CyclotomicLayer.exists_mem_stabilizer_toZModPow_degreeComponent_ne_zero (q : Nat.Primes) :
    ∃ n, ∀ P : Ideal (𝓞 ℚ̄), P.IsPrime → P.comap (ringOfIntegersIncl K.1) = v.asIdeal →
      ∃ σ ∈ MulAction.stabilizer Gal(ℚ̄/ℚ) P, σ ∈ K.1.fixingSubgroup ∧
        PadicInt.toZModPow n (Multiplicative.toAdd (degreeComponent q σ)) ≠ 0 := by sorry
