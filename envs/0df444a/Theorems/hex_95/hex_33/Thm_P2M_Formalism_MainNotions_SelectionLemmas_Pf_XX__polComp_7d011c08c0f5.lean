-- Prove2me | Theorems.hex_95.hex_33.Thm_P2M_Formalism_MainNotions_SelectionLemmas_Pf_XX__polComp_7d011c08c0f5
-- name    : P2M_Formalism_MainNotions_SelectionLemmas_Pf_XX__polComp_7d011c08c0f5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:04:43.961379+00:00
-- url     : https://prove2.me/theorems/9533f800-21ca-5560-bab4-ebafd1bc40bc
-- title:
--   P2 M Formalism Main Notions Selection Lemmas Pf XX  pol Comp 7d011c08c0f5: P2 M Formalism Main Notions Selection Lemmas Pf XX  pol Comp 7d011c08c0f5
-- statement:
--   The P2 M Formalism Main Notions Selection Lemmas Pf XX  pol Comp 7d011c08c0f5 construction uses the P2 M Formalism Main Notions Selection Lemmas Pf XX  pol Comp 7d011c08c0f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SegmentReductionOfColumnWords.lean#L93-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SegmentReductionOfColumnWords.lean#L93-L131

import Definitions.hex_c3.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNeZeroOfResidueNeZero
import Definitions.hex_36.hex_25.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SegmentReductionOfColumnWords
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

theorem P2M_Formalism_MainNotions_SelectionLemmas_Pf_XX__polComp_7d011c08c0f5 (O : Type) [CommRing O] (r K : ℕ) [NeZero r] [NeZero K] {n' : ℕ} [NeZero n'] (F : Frames n' r)
    (j : ℤ) (m : ℤ → ℤ) (th o : ℤ → ℝ) (β : ℤ → ℕ) {x : SegRing O r K} (hx : x ∈ XX' O r K F j m th o) :
    polComp O (r + K) β x ∈ XX' O r K F j m th o := by sorry

alias «Formalism».«MainNotions».«SelectionLemmas».«Pf».«XX'_polComp» := P2M_Formalism_MainNotions_SelectionLemmas_Pf_XX__polComp_7d011c08c0f5
