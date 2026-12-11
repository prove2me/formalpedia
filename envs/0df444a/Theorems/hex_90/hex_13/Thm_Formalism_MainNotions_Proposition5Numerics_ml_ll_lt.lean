-- Prove2me | Theorems.hex_90.hex_13.Thm_Formalism_MainNotions_Proposition5Numerics_ml_ll_lt
-- name    : Formalism.MainNotions.Proposition5Numerics.ml_ll_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:15:33.351928+00:00
-- url     : https://prove2.me/theorems/90134227-cc76-5842-94ef-8613eb280a56
-- title:
--   Proposition5 Numerics: ml ll lt
-- statement:
--   The Proposition5 Numerics construction uses the ml ll lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PosULeIff.lean#L42-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PosULeIff.lean#L42-L54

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
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} {nL : ZMod J → ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.ml_ll_lt (hV : Fr.Valid L₁ N₁) (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card) (j : ZMod J) (u : ℕ)
    (hu : u < nL j + r) (j' : ZMod J) (l : Fin (nL j')) :
    mlPos Fr nL (ML.ll j' l) ∈ SLt j (posU Fr (nL j) (segZ j) u) ↔ j' = j ∧ l.val < u := by sorry
