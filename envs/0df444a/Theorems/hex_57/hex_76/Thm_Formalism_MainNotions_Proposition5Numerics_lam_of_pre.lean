-- Prove2me | Theorems.hex_57.hex_76.Thm_Formalism_MainNotions_Proposition5Numerics_lam_of_pre
-- name    : Formalism.MainNotions.Proposition5Numerics.lam_of_pre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:05:53.010466+00:00
-- url     : https://prove2.me/theorems/5776aae6-427f-530b-9e01-b6a4685fc70b
-- title:
--   Proposition5 Numerics: lam of pre
-- statement:
--   The Proposition5 Numerics construction uses the lam of pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PreChainLe.lean#L331-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PreChainLe.lean#L331-L343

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

theorem Formalism.MainNotions.Proposition5Numerics.lam_of_pre {K : ℕ} [NeZero K] (hV : Fr.Valid L₁ N₁)
    (hsgn : ∀ j l, Dt.sgn j l = decide (Even (llPos Fr (segZ j) l.val)))
    (No : MvPolynomial (TL J Dt.nL r × Fin K) O) (S : Set (ZMod J × ℤ)) (T : Set (TL J Dt.nL r))
    (hpre : tlPos Fr Dt.nL ⁻¹' S = T) (M : ℤ)
    (h : lam1S Dt.trueLet T (MvPolynomial.map (algebraMap O (KK O)) No) ≤ ((M : ℤ) : WithBot ℤ)) :
    lam1S (LSeg J) S (xiNo Fr O K Dt.nL No) ≤ ((M : ℤ) : WithBot ℤ) := by sorry
