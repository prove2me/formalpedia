-- Prove2me | Theorems.hex_75.hex_c0.Thm_Formalism_MainNotions_EmbeddingTypes_len_le_of_kill
-- name    : Formalism.MainNotions.EmbeddingTypes.len_le_of_kill
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:41:27.442511+00:00
-- url     : https://prove2.me/theorems/75c0941b-18fd-5282-8e1c-dac73bd62f0a
-- title:
--   Embedding Types: len le of kill
-- statement:
--   The Embedding Types construction uses the len le of kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L297-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L297-L330

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]

theorem Formalism.MainNotions.EmbeddingTypes.len_le_of_kill [IsFractionRing O LL] {k : ℕ} (T : Submodule O (Fin k → LL))
    (hT : ∀ v, v ∈ T ↔ ∀ j, v j ∈ Set.range (algebraMap O LL))
    (N : Submodule O ((Fin k → LL) ⧸ T)) (c : ℕ)
    (hk : ∀ x ∈ N, (((PD.p : ℕ) : O) ^ c) • x = 0) :
    Module.length O N ≤ (k : ℕ∞) * (c : ℕ∞) * lenOl PD (O := O) := by sorry
