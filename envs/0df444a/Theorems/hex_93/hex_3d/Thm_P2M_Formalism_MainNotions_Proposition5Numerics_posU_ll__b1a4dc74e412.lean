-- Prove2me | Theorems.hex_93.hex_3d.Thm_P2M_Formalism_MainNotions_Proposition5Numerics_posU_ll__b1a4dc74e412
-- name    : P2M_Formalism_MainNotions_Proposition5Numerics_posU_ll__b1a4dc74e412
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T16:50:32.6828+00:00
-- url     : https://prove2.me/theorems/933d44c5-b2a8-5549-899f-97fe8a566ceb
-- title:
--   P2 M Formalism Main Notions Proposition5 Numerics pos U ll  b1a4dc74e412: P2 M Formalism Main Notions Proposition5 Numerics pos U ll  b1a4dc74e412
-- statement:
--   The P2 M Formalism Main Notions Proposition5 Numerics pos U ll  b1a4dc74e412 construction uses the P2 M Formalism Main Notions Proposition5 Numerics pos U ll  b1a4dc74e412 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PosULeIff.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PosULeIff.lean#L24-L26

import Definitions.hex_23.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_FrMemLetters
import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}

theorem P2M_Formalism_MainNotions_Proposition5Numerics_posU_ll__b1a4dc74e412 (j : ℤ) (N : ℕ) (l : ℕ) (hl : l < N) : posU Fr N j l = llPos Fr j l := by sorry

alias «Formalism».«MainNotions».«Proposition5Numerics».«posU_ll'» := P2M_Formalism_MainNotions_Proposition5Numerics_posU_ll__b1a4dc74e412
