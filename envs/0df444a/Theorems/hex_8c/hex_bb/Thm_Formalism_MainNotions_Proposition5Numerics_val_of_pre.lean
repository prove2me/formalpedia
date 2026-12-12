-- Prove2me | Theorems.hex_8c.hex_bb.Thm_Formalism_MainNotions_Proposition5Numerics_val_of_pre
-- name    : Formalism.MainNotions.Proposition5Numerics.val_of_pre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:22:58.215167+00:00
-- url     : https://prove2.me/theorems/8cbbf50a-c8f4-5043-aba9-eb529aaff2f8
-- title:
--   Proposition5 Numerics: val of pre
-- statement:
--   The Proposition5 Numerics construction uses the val of pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PreChainLe.lean#L310-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PreChainLe.lean#L310-L329

import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Definitions.hex_35.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PreChainLe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable [NeZero r]

theorem Formalism.MainNotions.Proposition5Numerics.val_of_pre (hV : Fr.Valid L₁ N₁) (hsgn : ∀ j l, Dt.sgn j l = decide (Even (llPos Fr (segZ j) l.val)))
    (Go : MvPolynomial (ML J Dt.nL r × Fin r) O) (S : Set (ZMod J × ℤ)) (T : Set (ML J Dt.nL r))
    (hpre : mlPos Fr Dt.nL ⁻¹' S = T) (t : ℝ)
    (h : geZ (valS Dt.modelLet T (MvPolynomial.map (algebraMap O (KK O)) Go)) t) :
    geZ (valS (LSeg J) S (xiPl Fr O Dt.nL Go)) t := by sorry
