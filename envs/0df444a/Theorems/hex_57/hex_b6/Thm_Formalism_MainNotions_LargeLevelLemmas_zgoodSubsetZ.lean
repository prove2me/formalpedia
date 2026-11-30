-- Prove2me | Theorems.hex_57.hex_b6.Thm_Formalism_MainNotions_LargeLevelLemmas_zgoodSubsetZ
-- name    : Formalism.MainNotions.LargeLevelLemmas.zgoodSubsetZ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:32:04.376958+00:00
-- url     : https://prove2.me/theorems/57b6c942-cc6d-4b17-9667-403ef92f7a0a
-- title:
--   Large Level Lemmas: zgood Subset Z
-- statement:
--   The Large Level Lemmas construction uses the zgood Subset Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LargeLevelLemmas.lean#L174-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LargeLevelLemmas.lean#L174-L178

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

theorem Formalism.MainNotions.LargeLevelLemmas.zgoodSubsetZ (i : D.nd.Loc) : D.nd.Zgood i ⊆ D.nd.Z i := by sorry
