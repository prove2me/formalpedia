-- Prove2me | Theorems.hex_99.hex_02.Thm_Formalism_MainNotions_SelectionLemmas_Pf_lam_eval
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.lam_eval
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:02:24.149138+00:00
-- url     : https://prove2.me/theorems/990217f8-c0a2-54f9-8586-445cdf45d851
-- title:
--   Pf: lam eval
-- statement:
--   The Pf construction uses the lam eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/LamImgApply.lean#L68-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/LamImgApply.lean#L68-L113

import Definitions.hex_22.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LamSatRestrict
import Definitions.hex_2a.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LamImgApply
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
variable {n' r : ℕ} [NeZero n'] (X : Dat n' r) (p K : ℕ)

theorem Formalism.MainNotions.SelectionLemmas.Pf.lam_eval (hG : LamGeo X p K) (m : Fin X.F.J → (ℤ × Fin (r + K) →₀ ℕ))
    (hm : ∀ j v, m j v ≠ 0 → v ∈ okVars X.F K (j.val : ℤ)) (j0 : Fin X.F.J) (x0 : ℤ) (hx0 : x0 ∈ X.toLate (j0.val : ℤ))
    (c : Fin (r + K)) :
    (∑ j, imgMon (X.lamG K j) (X.lamE p K j) (m j)) (posOf n' x0, c) =
      X.Pz p K (j0.val : ℤ) x0 * (m j0 (x0, c) + X.Qc p K (j0.val : ℤ) * segmentWeightExponent X K m (posOf n' x0) c) := by sorry
