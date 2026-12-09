-- Prove2me | Theorems.hex_4d.hex_8e.Thm_Formalism_MainNotions_TestSideWords_NSet_disj
-- name    : Formalism.MainNotions.TestSideWords.NSet_disj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:29:08.729054+00:00
-- url     : https://prove2.me/theorems/4d8efbad-dc25-5d97-a5bc-a5eea29d6ade
-- title:
--   Test Side Words: NSet disj
-- statement:
--   The Test Side Words construction uses the NSet disj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/JointEIntList.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/JointEIntList.lean#L25-L30

import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
variable {r J : ℕ} (nL : ZMod J → ℕ)

theorem Formalism.MainNotions.TestSideWords.NSet_disj {j j' : ZMod J} (h : j ≠ j') (u u' : ℕ) : Disjoint (NSet (r := r) nL j u) (NSet nL j' u') := by sorry
