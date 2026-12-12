-- Prove2me | Theorems.hex_b2.hex_98.Thm_Formalism_MainNotions_Proposition5Numerics_XXb_Mx_even
-- name    : Formalism.MainNotions.Proposition5Numerics.XXb.Mx_even
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:51:29.273331+00:00
-- url     : https://prove2.me/theorems/b298cb58-2ef5-5b43-a9b4-d2338668ea57
-- title:
--   XXb: Mx even
-- statement:
--   The XXb construction uses the Mx even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembXXb.lean#L25-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembXXb.lean#L25-L40

import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition
import Definitions.hex_17.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembXXb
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
open Formalism.MainNotions.Proposition5Numerics.XXb
variable (p : ℕ) {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] (Fr : Frames n' r) (deg : Fin n' → ℕ) (Y : ℝ) (N₁ G' cP : ℕ)
  {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J) (dNo : TL J Dt.nL r → ℕ) (ka : ZMod J → ℕ → Fin K → ℤ)

theorem Formalism.MainNotions.Proposition5Numerics.XXb.Mx_even {L₁ N₁' : ℕ} (hV : Fr.Valid L₁ N₁') (hnL : ∀ j, Dt.nL j = (Fr.LLset (segZ j)).card) (j : ZMod J) (u : ℕ)
    (hu : u < Dt.nL j + r) (he : Even (pU p O Fr Dt j u)) :
    Mx p O Fr cP Dt ka j (pU p O Fr Dt j u) = ka j (u + 1) 0 + 4 * (cP : ℤ) := by sorry
