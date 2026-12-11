-- Prove2me | Theorems.hex_81.hex_57.Thm_Formalism_MainNotions_Proposition5Numerics_upd_trueLet
-- name    : Formalism.MainNotions.Proposition5Numerics.upd_trueLet
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T21:59:22.831737+00:00
-- url     : https://prove2.me/theorems/8157c06b-2cf6-5319-8db6-09f73a3f94c5
-- title:
--   Proposition5 Numerics: upd true Let
-- statement:
--   The Proposition5 Numerics construction uses the upd true Let property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/GramExponentArithmetic.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/GramExponentArithmetic.lean#L98-L102

import Definitions.hex_37.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickCore
import Definitions.hex_b4.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Imports
import Definitions.hex_99.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_BinomCombFOnFinset
import Definitions.hex_76.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_VBBMonomialOne
import Definitions.hex_79.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SizeStep
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
import Definitions.hex_2e.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_GramExponentArithmetic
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {n' r : ℕ} [NeZero n'] [NeZero r] (Fr : Frames n' r) [NeZero Fr.J] (p : ℕ) (deg : Fin n' → ℕ) (Y : ℝ) (k : ℕ)
  (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {K : ℕ} [NeZero K]

theorem Formalism.MainNotions.Proposition5Numerics.upd_trueLet {J : ℕ} (Dt : SignedChainData p O r J) (th : ∀ j, Fin (Dt.nch j) → ℝ) (thL : ZMod J → Fin r → ℝ)
    (hthL : ∀ j (m : Fin r), m.val + 2 ≤ r → 0 < thL j m) : (updTh p O Dt th thL hthL).trueLet = Dt.trueLet := by sorry
