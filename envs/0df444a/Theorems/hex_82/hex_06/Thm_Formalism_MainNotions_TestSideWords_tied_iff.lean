-- Prove2me | Theorems.hex_82.hex_06.Thm_Formalism_MainNotions_TestSideWords_tied_iff
-- name    : Formalism.MainNotions.TestSideWords.tied_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:34:24.64783+00:00
-- url     : https://prove2.me/theorems/820640c8-1416-5a2f-8a4d-6eb265adf080
-- title:
--   Test Side Words: tied iff
-- statement:
--   The Test Side Words construction uses the tied iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/MemLin.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/MemLin.lean#L32-L35

import Definitions.hex_a8.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Proposition5Gram
import Definitions.hex_a4.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationBoundDetPowerFactor
import Definitions.hex_82.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MulLaurentSup
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_cd.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemLin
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.G.GLWeightTheory
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (deg : Fin n' → ℕ) (Y : ℝ) (k : ℕ) (mS : ℕ)
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {J : ℕ} (K : ℕ) [NeZero K]

theorem Formalism.MainNotions.TestSideWords.tied_iff (Dt : SignedChainData p O r J) (dPl : TL J Dt.nL r → ℕ) (ka : ZMod J → ℕ → Fin K → ℤ) :
    Tied Fr p deg Y k mS K Dt dPl ka ↔ TwistedSubstitutionGrowthBound Fr p deg Y k mS K (1 / 8) (3 / 8) Dt dPl ka := by sorry
