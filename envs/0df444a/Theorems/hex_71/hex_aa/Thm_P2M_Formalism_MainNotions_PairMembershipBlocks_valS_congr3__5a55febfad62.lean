-- Prove2me | Theorems.hex_71.hex_aa.Thm_P2M_Formalism_MainNotions_PairMembershipBlocks_valS_congr3__5a55febfad62
-- name    : P2M_Formalism_MainNotions_PairMembershipBlocks_valS_congr3__5a55febfad62
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T05:39:39.544324+00:00
-- url     : https://prove2.me/theorems/71aa078f-46f1-53bf-a248-2747cbcfd7d3
-- title:
--   P2 M Formalism Main Notions Pair Membership Blocks val S congr3  5a55febfad62: P2 M Formalism Main Notions Pair Membership Blocks val S congr3  5a55febfad62
-- statement:
--   The P2 M Formalism Main Notions Pair Membership Blocks val S congr3  5a55febfad62 construction uses the P2 M Formalism Main Notions Pair Membership Blocks val S congr3  5a55febfad62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/UpdDModelLet.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/UpdDModelLet.lean#L71-L75

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_29.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_UpdDModelLet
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}
variable (Dt : SignedChainData p O r J) (d : TL J Dt.nL r → ℕ)
    (th : ∀ j, Fin (Dt.nch j) → ℝ) (thL : ZMod J → Fin r → ℝ) (h : ∀ j (m : Fin r), m.val + 2 ≤ r → 0 < thL j m)

theorem P2M_Formalism_MainNotions_PairMembershipBlocks_valS_congr3__5a55febfad62 {Kf : Type} [Field Kf] {ι : Type} {r : ℕ} [NeZero r] {LL LL' : Letters ι} {S S' : Set ι}
    {F F' : MvPolynomial (ι × Fin r) Kf} (h1 : LL = LL') (h2 : S = S') (h3 : F = F') :
    valS LL S F = valS LL' S' F' := by sorry

alias «Formalism».«MainNotions».«PairMembershipBlocks».«valS_congr3'» := P2M_Formalism_MainNotions_PairMembershipBlocks_valS_congr3__5a55febfad62
