-- Prove2me | Theorems.hex_68.hex_62.Thm_P2M_Formalism_MainNotions_Proposition5Numerics_posU_fr__ff8d3385e0a7
-- name    : P2M_Formalism_MainNotions_Proposition5Numerics_posU_fr__ff8d3385e0a7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T16:55:45.130177+00:00
-- url     : https://prove2.me/theorems/68622fdd-b787-5cea-ac28-f271f9b0fad9
-- title:
--   P2 M Formalism Main Notions Proposition5 Numerics pos U fr  ff8d3385e0a7: P2 M Formalism Main Notions Proposition5 Numerics pos U fr  ff8d3385e0a7
-- statement:
--   The P2 M Formalism Main Notions Proposition5 Numerics pos U fr  ff8d3385e0a7 construction uses the P2 M Formalism Main Notions Proposition5 Numerics pos U fr  ff8d3385e0a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PosULeIff.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PosULeIff.lean#L28-L30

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

theorem P2M_Formalism_MainNotions_Proposition5Numerics_posU_fr__ff8d3385e0a7 (j : ℤ) (N : ℕ) (i : ℕ) : posU Fr N j (N + i) = Fr.fr j i := by sorry

alias «Formalism».«MainNotions».«Proposition5Numerics».«posU_fr'» := P2M_Formalism_MainNotions_Proposition5Numerics_posU_fr__ff8d3385e0a7
