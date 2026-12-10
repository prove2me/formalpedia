-- Prove2me | Theorems.hex_9f.hex_82.Thm_Formalism_MainNotions_TestSideWords_greedy_one
-- name    : Formalism.MainNotions.TestSideWords.greedy_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:31:24.847487+00:00
-- url     : https://prove2.me/theorems/9f82971f-c054-5c70-a9ad-3ca97cb45bbe
-- title:
--   Test Side Words: greedy one
-- statement:
--   The Test Side Words construction uses the greedy one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/JointEIntList.lean#L265-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/JointEIntList.lean#L265-L277

import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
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
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
variable (D : Formalism.BasicNotions.D7) {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}
  [NeZero J] [NeZero r] (K : ℕ) [NeZero K] [CharZero (KK O)] (Dt : SignedChainData p O r J)

theorem Formalism.MainNotions.TestSideWords.greedy_one (S : UniformizedDVR p O) (i : NIdx Dt) (y : MvPolynomial (TL J Dt.nL r × Fin K) (KK O)) :
    ∃ mu, vBB (O := O) p (eeN D K Dt i mu y) ≤ vBB (O := O) p y := by sorry
