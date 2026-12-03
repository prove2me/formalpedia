-- Prove2me | Theorems.hex_bb.hex_e9.Thm_GroundTheory_ProfCoh_exists_sum_mul_div_localDegree_eq_one
-- name    : GroundTheory.ProfCoh.exists_sum_mul_div_localDegree_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:10:05.316377+00:00
-- url     : https://prove2.me/theorems/bbe922a0-9e75-5b9b-a6a9-5aa31fc8f4f2
-- title:
--   Prof Coh: exists sum mul div local Degree eq one
-- statement:
--   The Prof Coh construction uses the exists sum mul div local Degree eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegreeGen.lean#L43-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegreeGen.lean#L43-L135

import Mathlib
import Definitions.hex_f1.hex_45.Def_GroundTheory_GlobalFields_SplittingFromInequality_Decomposition
import Definitions.hex_5a.hex_21.Def_GroundTheory_GlobalFields_FirstInequality
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_f0.hex_0b.Def_GroundTheory_GlobalFields_IdeleClassGroup_InvariantsGalois
import Definitions.hex_16.hex_90.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteMap
import Definitions.hex_41.hex_54.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegreeGen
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
open NumberField IntermediateField GroundTheory.Global FiniteSubfield IsDedekindDomain Module
open scoped GroundTheory.Global.SemiLocal Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K E : FiniteSubfield} [Fact (K ≤ E)] [IsGalois K.1 E.1]
variable (E)

theorem GroundTheory.ProfCoh.exists_sum_mul_div_localDegree_eq_one [IsCyclic Gal(E.1/K.1)] :
    ∃ (s : Finset (HeightOneSpectrum (𝓞 K.1))) (c : HeightOneSpectrum (𝓞 K.1) → ℤ),
      (∀ v ∈ s, localDegree E v ∣ finrank K.1 E.1) ∧
        ∑ v ∈ s, c v * ((finrank K.1 E.1 / localDegree E v : ℕ) : ℤ) = 1 := by sorry
