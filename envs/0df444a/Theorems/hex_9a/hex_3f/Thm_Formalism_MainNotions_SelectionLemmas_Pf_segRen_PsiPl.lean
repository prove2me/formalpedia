-- Prove2me | Theorems.hex_9a.hex_3f.Thm_Formalism_MainNotions_SelectionLemmas_Pf_segRen_PsiPl
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.segRen_PsiPl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:04:28.38633+00:00
-- url     : https://prove2.me/theorems/9a3f9518-4e4e-4b63-abd7-a87fc0a3b3c4
-- title:
--   Pf: seg Ren Psi Pl
-- statement:
--   The Pf construction uses the seg Ren Psi Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SumSingleApplyZero.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SumSingleApplyZero.lean#L35-L40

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.segRen_PsiPl (O : Type) [CommRing O] (j : ℤ) (ν : Fin (segN X.F j + 1) → Fin r → ℤ)
    (I : ℤ → Finset (Fin r)) :
    segRen X.F j O (r + K) (PsiPl O ν I) = rename (gp X K j) (Psi O ν I) := by sorry
