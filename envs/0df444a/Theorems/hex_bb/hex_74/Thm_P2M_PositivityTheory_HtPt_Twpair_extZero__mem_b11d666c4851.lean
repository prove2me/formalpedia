-- Prove2me | Theorems.hex_bb.hex_74.Thm_P2M_PositivityTheory_HtPt_Twpair_extZero__mem_b11d666c4851
-- name    : P2M_PositivityTheory_HtPt_Twpair_extZero__mem_b11d666c4851
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:46:26.004957+00:00
-- url     : https://prove2.me/theorems/bb74e459-4add-51aa-a109-11b0f6792c51
-- title:
--   P2 M Positivity Theory Ht Pt Twpair ext Zero  mem b11d666c4851: P2 M Positivity Theory Ht Pt Twpair ext Zero  mem b11d666c4851
-- statement:
--   The P2 M Positivity Theory Ht Pt Twpair ext Zero  mem b11d666c4851 construction uses the P2 M Positivity Theory Ht Pt Twpair ext Zero  mem b11d666c4851 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpairAlg.lean#L90-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpairAlg.lean#L90-L115

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
import Definitions.hex_f2.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpairAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpair
variable {R : Type} [CommRing R] {T : Type} [CommGroup T]

theorem P2M_PositivityTheory_HtPt_Twpair_extZero__mem_b11d666c4851 {H : Subgroup T} {A : Subalgebra R (H → R)} (hA : IsHopfOrder A) (t s : T)
    {g : H × H → R} (hg : g ∈ prodSpan A) : extZero₂ H t s g ∈ prodSpan (indOrder H.subtype A) := by sorry

alias «PositivityTheory».«HtPt».«Twpair».«extZero₂_mem» := P2M_PositivityTheory_HtPt_Twpair_extZero__mem_b11d666c4851
