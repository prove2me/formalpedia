-- Prove2me | Theorems.hex_ba.hex_ac.Thm_Formalism_MainNotions_LargeLevelLemmas_endomorphism_bound_at_good_points
-- name    : Formalism.MainNotions.LargeLevelLemmas.endomorphism_bound_at_good_points
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:45:25.962497+00:00
-- url     : https://prove2.me/theorems/baacc1c4-6f20-53e8-be49-23e32324794c
-- title:
--   Large Level Lemmas: endomorphism bound at good points
-- statement:
--   The Large Level Lemmas construction uses the endomorphism bound at good points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LargeLevelLemmas.lean#L180-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LargeLevelLemmas.lean#L180-L181

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {D : D7}

theorem Formalism.MainNotions.LargeLevelLemmas.endomorphism_bound_at_good_points (h : Formalism.MainNotions.TruncatedSeriesCountingIdentities.HodgeTateFromSandwich D) : HodgeTateFromSandwich D := by sorry
