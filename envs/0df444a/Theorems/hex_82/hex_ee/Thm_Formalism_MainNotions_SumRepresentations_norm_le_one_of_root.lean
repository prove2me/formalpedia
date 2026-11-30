-- Prove2me | Theorems.hex_82.hex_ee.Thm_Formalism_MainNotions_SumRepresentations_norm_le_one_of_root
-- name    : Formalism.MainNotions.SumRepresentations.norm_le_one_of_root
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:00:59.1778+00:00
-- url     : https://prove2.me/theorems/82ee6815-3b9b-5014-9695-593a155d516f
-- title:
--   Sum Representations: norm le one of root
-- statement:
--   The Sum Representations construction uses the norm le one of root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L933-L954
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L933-L954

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

theorem Formalism.MainNotions.SumRepresentations.norm_le_one_of_root {K : Type} [NormedField K] [IsUltrametricDist K] (y : K) (p : K[X])
    (hp : p.Monic) (hc : ∀ k, ‖p.coeff k‖ ≤ 1) (hy : p.eval y = 0) : ‖y‖ ≤ 1 := by sorry
