-- Prove2me | Theorems.hex_8c.hex_25.Thm_Formalism_MainNotions_SelectionLemmas_Pf_castAdd_ne_natAdd
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.castAdd_ne_natAdd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:00:41.794051+00:00
-- url     : https://prove2.me/theorems/8c256798-112d-58f7-8886-b8a0d5d02399
-- title:
--   Pf: cast Add ne nat Add
-- statement:
--   The Pf construction uses the cast Add ne nat Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SumSingleApplyZero.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SumSingleApplyZero.lean#L51-L56

import Definitions.hex_07.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DplusLeBeS
import Definitions.hex_9a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumSingleApplyZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {n' r : ℕ} [NeZero n'] [NeZero r] (X : Dat n' r) (K : ℕ)

theorem Formalism.MainNotions.SelectionLemmas.Pf.castAdd_ne_natAdd (a : Fin r) (c : Fin K) : Fin.castAdd K a ≠ Fin.natAdd r c := by sorry
