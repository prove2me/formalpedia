-- Prove2me | Theorems.hex_6e.hex_57.Thm_P2M_Formalism_MainNotions_Proposition5Numerics_w_lt_posU__1dabe32ef29a
-- name    : P2M_Formalism_MainNotions_Proposition5Numerics_w_lt_posU__1dabe32ef29a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T16:53:42.771877+00:00
-- url     : https://prove2.me/theorems/6e57eec9-17cb-5c07-8f95-d22ab93241c6
-- title:
--   P2 M Formalism Main Notions Proposition5 Numerics w lt pos U  1dabe32ef29a: P2 M Formalism Main Notions Proposition5 Numerics w lt pos U  1dabe32ef29a
-- statement:
--   The P2 M Formalism Main Notions Proposition5 Numerics w lt pos U  1dabe32ef29a construction uses the P2 M Formalism Main Notions Proposition5 Numerics w lt pos U  1dabe32ef29a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PosULeIff.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PosULeIff.lean#L32-L34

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

theorem P2M_Formalism_MainNotions_Proposition5Numerics_w_lt_posU__1dabe32ef29a (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (j : ℤ) (N : ℕ) (hN : N = (Fr.LLset j).card) (i u : ℕ) (hi : i < r)
    (hu : u < N + r) : Fr.fr (j - 1) i < posU Fr N j u := by sorry

alias «Formalism».«MainNotions».«Proposition5Numerics».«w_lt_posU'» := P2M_Formalism_MainNotions_Proposition5Numerics_w_lt_posU__1dabe32ef29a
