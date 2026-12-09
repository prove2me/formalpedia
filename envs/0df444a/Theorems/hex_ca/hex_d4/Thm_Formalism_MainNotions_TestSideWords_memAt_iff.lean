-- Prove2me | Theorems.hex_ca.hex_d4.Thm_Formalism_MainNotions_TestSideWords_memAt_iff
-- name    : Formalism.MainNotions.TestSideWords.memAt_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:31:40.455829+00:00
-- url     : https://prove2.me/theorems/cad4a62f-a059-56eb-84e3-97a30281a2f0
-- title:
--   Test Side Words: mem At iff
-- statement:
--   The Test Side Words construction uses the mem At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/MemLin.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/MemLin.lean#L49-L54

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

theorem Formalism.MainNotions.TestSideWords.memAt_iff (p : ℕ) {n' r K m : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (hk : m + 1 = r + K) (Fr : Frames n' r) (deg : Fin n' → ℕ) (Y : ℝ) (N₁ G' cP : ℕ)
    (F : MvPolynomial (TV n' (m + 1)) (KK O)) :
    MemAt p O hk Fr deg Y N₁ G' cP F ↔ MemAtG (1 / 8) (3 / 8) p O hk Fr deg Y N₁ G' cP F := by sorry
