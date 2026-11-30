-- Prove2me | Theorems.hex_a0.hex_61.Thm_Formalism_MainNotions_LargeLevelLemmas_sum_padicValNat_range
-- name    : Formalism.MainNotions.LargeLevelLemmas.sum_padicValNat_range
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:45:22.604655+00:00
-- url     : https://prove2.me/theorems/a061c6b7-77f3-5dcf-ada6-00b7514df1a2
-- title:
--   Large Level Lemmas: sum padic Val Nat range
-- statement:
--   The Large Level Lemmas construction uses the sum padic Val Nat range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LargeLevelLemmas.lean#L105-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LargeLevelLemmas.lean#L105-L111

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

theorem Formalism.MainNotions.LargeLevelLemmas.sum_padicValNat_range (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), padicValNat p k = padicValNat p n.factorial := by sorry
