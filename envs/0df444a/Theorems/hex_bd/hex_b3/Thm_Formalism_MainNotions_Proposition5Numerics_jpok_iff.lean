-- Prove2me | Theorems.hex_bd.hex_b3.Thm_Formalism_MainNotions_Proposition5Numerics_jpok_iff
-- name    : Formalism.MainNotions.Proposition5Numerics.jpok_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T21:59:09.216034+00:00
-- url     : https://prove2.me/theorems/bdb31fbb-a08b-525e-9272-faffcaabfd60
-- title:
--   Proposition5 Numerics: jpok iff
-- statement:
--   The Proposition5 Numerics construction uses the jpok iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/GramExponentArithmetic.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/GramExponentArithmetic.lean#L83-L85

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

theorem Formalism.MainNotions.Proposition5Numerics.jpok_iff {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J) (dNo : TL J Dt.nL r → ℕ) (ka : ZMod J → ℕ → Fin K → ℤ)
    (e : Module.End (KK O) (MvPolynomial (TL J Dt.nL r × Fin K) (KK O))) :
    JPOK p O Dt dNo ka e ↔ JPOK' p O Dt.nL Dt.trueLet dNo ka e := by sorry
