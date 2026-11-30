-- Prove2me | Theorems.hex_cc.hex_3a.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restr_setTau_tau
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.restr_setTau_tau
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:45:09.699498+00:00
-- url     : https://prove2.me/theorems/cc3a9538-783a-52a8-9ea2-30ddf3f3dd7e
-- title:
--   Pf: restr set Tau tau
-- statement:
--   The Pf construction uses the restr set Tau tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TauDegreeOnPathBound.lean#L70-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TauDegreeOnPathBound.lean#L70-L90

import Definitions.hex_9a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumSingleApplyZero
import Definitions.hex_59.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_OldestLetterInSegment
import Definitions.hex_a1.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TauDegreeOnPathBound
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
variable {n' r : ℕ} [NeZero n'] [NeZero r] (X : Dat n' r) (p K : ℕ) [NeZero K]

theorem Formalism.MainNotions.SelectionLemmas.Pf.restr_setTau_tau (hX : X.Hyp p K) (j : ℤ) (b : ℤ → ℕ) (e : Fin r → ℕ) (i' : Fin r) :
    X.restr j (X.setTau j b e) (X.F.fr j i'.val) = e i' := by sorry
