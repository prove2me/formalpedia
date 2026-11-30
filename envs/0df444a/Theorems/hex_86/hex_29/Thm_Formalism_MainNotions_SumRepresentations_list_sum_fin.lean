-- Prove2me | Theorems.hex_86.hex_29.Thm_Formalism_MainNotions_SumRepresentations_list_sum_fin
-- name    : Formalism.MainNotions.SumRepresentations.list_sum_fin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:30:37.702079+00:00
-- url     : https://prove2.me/theorems/862965ef-9031-495f-bccb-449dca5680d7
-- title:
--   Sum Representations: list sum fin
-- statement:
--   The Sum Representations construction uses the list sum fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L457-L463
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L457-L463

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

theorem Formalism.MainNotions.SumRepresentations.list_sum_fin {M α : Type} [AddCommMonoid M] (l : List α) (F : α → M) :
    (l.map F).sum = ∑ j : Fin l.length, F (l.get j) := by sorry
