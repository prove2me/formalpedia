-- Prove2me | Theorems.hex_ba.hex_7a.Thm_Formalism_MainNotions_SelectionLemmas_Pf_kfr_lt
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.kfr_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:58:44.457328+00:00
-- url     : https://prove2.me/theorems/ba7a4ed6-2b35-514b-b7fb-7a3bddb3c6ca
-- title:
--   Pf: kfr lt
-- statement:
--   The Pf construction uses the kfr lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/PsiCutSupported.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/PsiCutSupported.lean#L16-L23

import Definitions.hex_5c.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_KillOfEmpty
import Definitions.hex_29.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NegDminusLeMu
import Definitions.hex_8f.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_PsiCutSupported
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
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.kfr_lt (hV : F.Valid L₁ N₁) (j : ℤ) {a b : ℕ} (hab : a < b) (hb : b < r) : F.fr j a < F.fr j b := by sorry
