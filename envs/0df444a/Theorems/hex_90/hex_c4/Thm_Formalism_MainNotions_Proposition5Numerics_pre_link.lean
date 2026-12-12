-- Prove2me | Theorems.hex_90.hex_c4.Thm_Formalism_MainNotions_Proposition5Numerics_pre_link
-- name    : Formalism.MainNotions.Proposition5Numerics.pre_link
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:13:38.987014+00:00
-- url     : https://prove2.me/theorems/90c43316-af7d-5a38-ac0c-3a063c187590
-- title:
--   Proposition5 Numerics: pre link
-- statement:
--   The Proposition5 Numerics construction uses the pre link property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PreChainLe.lean#L187-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PreChainLe.lean#L187-L254

import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Definitions.hex_35.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PreChainLe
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

theorem Formalism.MainNotions.Proposition5Numerics.pre_link (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (hnL : ∀ j, Dt.nL j = (Fr.LLset (segZ j)).card)
    (j : ZMod J) (mm : Fin r) (hmm : mm.val + 2 ≤ r) :
    mlPos Fr Dt.nL ⁻¹' SLt j (posU Fr (Dt.nL j) (segZ j) (Dt.nL j + (r - 1 - mm.val))) =
      Dt.linkML j mm ∪ {y | ∃ m' : Fin r, mm < m' ∧ y = ML.lab j m'} := by sorry
