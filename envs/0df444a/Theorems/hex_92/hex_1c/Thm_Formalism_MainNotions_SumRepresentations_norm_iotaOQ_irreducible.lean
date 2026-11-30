-- Prove2me | Theorems.hex_92.hex_1c.Thm_Formalism_MainNotions_SumRepresentations_norm_iotaOQ_irreducible
-- name    : Formalism.MainNotions.SumRepresentations.norm_iotaOQ_irreducible
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:53:20.901865+00:00
-- url     : https://prove2.me/theorems/921ca1f6-9cf8-506b-b097-4cb33697c693
-- title:
--   Sum Representations: norm iota OQ irreducible
-- statement:
--   The Sum Representations construction uses the norm iota OQ irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L982-L993
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L982-L993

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
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (i : N.Loc)

theorem Formalism.MainNotions.SumRepresentations.norm_iotaOQ_irreducible {ϖ : N.O i} (hϖ : Irreducible ϖ) : ‖iotaOQ N A i ϖ‖ < 1 := by sorry
