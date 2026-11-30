-- Prove2me | Theorems.hex_b8.hex_b5.Thm_Formalism_MainNotions_SumRepresentations_finrank_biSup
-- name    : Formalism.MainNotions.SumRepresentations.finrank_biSup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:46:46.617831+00:00
-- url     : https://prove2.me/theorems/b8b5f406-a694-5234-9f65-a4d8990721cd
-- title:
--   Sum Representations: finrank bi Sup
-- statement:
--   The Sum Representations construction uses the finrank bi Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1519-L1530
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1519-L1530

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology

theorem Formalism.MainNotions.SumRepresentations.finrank_biSup {ι : Type} [DecidableEq ι] {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (T : ι → Submodule ℂ W) (hind : iSupIndep T) (s : Finset ι) :
    Module.finrank ℂ ↥(⨆ P ∈ s, T P) = ∑ P ∈ s, Module.finrank ℂ (T P) := by sorry
