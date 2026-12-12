-- Prove2me | Theorems.hex_b0.hex_25.Thm_Formalism_MainNotions_Proposition5Numerics_pre_chain_le
-- name    : Formalism.MainNotions.Proposition5Numerics.pre_chain_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:15:16.587773+00:00
-- url     : https://prove2.me/theorems/b0258653-3e30-584b-9825-a63efadb626f
-- title:
--   Proposition5 Numerics: pre chain le
-- statement:
--   The Proposition5 Numerics construction uses the pre chain le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PreChainLe.lean#L179-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PreChainLe.lean#L179-L185

import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Definitions.hex_35.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PreChainLe
import Theorems.hex_f9.hex_fd.Thm_Formalism_GM_DimensionMonotonicity_GlW_chain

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
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {n' r : ℕ} [NeZero n']
  {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} (Dt : SignedChainData p O r J)

theorem Formalism.MainNotions.Proposition5Numerics.pre_chain_le (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (hnL : ∀ j, Dt.nL j = (Fr.LLset (segZ j)).card)
    (hch : ∀ j (i : Fin (Dt.nch j)), Dt.chain j i =
      {x | x.isRight} ∪ {x | ∃ l : Fin (Dt.nL j), x = Sum.inl l ∧ l.val < i.val})
    (j : ZMod J) (i : Fin (Dt.nch j)) (u : ℕ) (hiu : i.val = u + 1) (hi : u < Dt.nL j) :
    mlPos Fr Dt.nL ⁻¹' SLe j (posU Fr (Dt.nL j) (segZ j) u) = Dt.chainML j i := by sorry
