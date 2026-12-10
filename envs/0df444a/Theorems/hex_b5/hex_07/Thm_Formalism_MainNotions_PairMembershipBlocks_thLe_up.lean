-- Prove2me | Theorems.hex_b5.hex_07.Thm_Formalism_MainNotions_PairMembershipBlocks_thLe_up
-- name    : Formalism.MainNotions.PairMembershipBlocks.thLe_up
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T06:09:55.376107+00:00
-- url     : https://prove2.me/theorems/b50774e7-213b-53b3-ab62-7f2afab377b2
-- title:
--   Pair Membership Blocks: th Le up
-- statement:
--   The Pair Membership Blocks construction uses the th Le up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffMonomial.lean#L145-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffMonomial.lean#L145-L155

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_e3.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffMonomial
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {n' r : ℕ} [NeZero n'] [NeZero r] (Fr : Frames n' r) (p : ℕ) (deg : Fin n' → ℕ) (Y : ℝ) (k : ℕ) (mS : ℕ)
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {J : ℕ} [NeZero J] (K : ℕ) [NeZero K]
  (Dt : SignedChainData p O r J)
variable {Fr p deg Y k mS K Dt}

theorem Formalism.MainNotions.PairMembershipBlocks.thLe_up {sc sL : ℝ} {loss : ℤ → ℕ → ℝ} {s : Fin n'} {ka : ZMod J → ℕ → Fin K → ℤ}
    {th : ∀ j, Fin (Dt.nch j) → ℝ} {thL : ZMod J → Fin r → ℝ}
    (hT : ThLe Fr p deg Y k mS K sc sL (fun jz u => loss jz u + cost1 Fr s jz u) Dt ka th thL) :
    ThLe Fr p deg Y k mS K sc sL loss Dt ka (thUp Fr Dt s th) (thLUp Fr Dt s thL) := by sorry
