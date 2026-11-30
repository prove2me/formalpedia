-- Prove2me | Theorems.hex_4b.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_fiber_card
-- name    : Formalism.MainNotions.ColumnSystems.Pf.fiber_card
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:12:05.548214+00:00
-- url     : https://prove2.me/theorems/4bf27634-9077-490f-b288-546515e3bca1
-- title:
--   Pf: fiber card
-- statement:
--   The Pf construction uses the fiber card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean#L362-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean#L362-L374

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r]
omit [NeZero r]

theorem Formalism.MainNotions.ColumnSystems.Pf.fiber_card (LL : ChainLetters N) (s : Set (Tx r LL)) (hs : ∀ x y : Tx r LL, x.1.1.mu = y.1.1.mu → x ∈ s → y ∈ s)
    (x0 : {x : Tx r LL // x ∈ s}) :
    Nat.card {y : {x : Tx r LL // x ∈ s} // y.1.1.1.mu = x0.1.1.1.mu} =
      Nat.card {I : ℤ → Finset (Fin r) // IsSt x0.1.1.1.mu I} := by sorry
