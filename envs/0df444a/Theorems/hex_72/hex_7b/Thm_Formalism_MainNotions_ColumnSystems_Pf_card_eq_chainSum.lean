-- Prove2me | Theorems.hex_72.hex_7b.Thm_Formalism_MainNotions_ColumnSystems_Pf_card_eq_chainSum
-- name    : Formalism.MainNotions.ColumnSystems.Pf.card_eq_chainSum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:03:34.096674+00:00
-- url     : https://prove2.me/theorems/727b2c14-00d2-5a1f-80b9-a2b0a336268e
-- title:
--   Pf: card eq chain Sum
-- statement:
--   The Pf construction uses the card eq chain Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean#L376-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean#L376-L413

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

theorem Formalism.MainNotions.ColumnSystems.Pf.card_eq_chainSum (hSt : StWeylAt) (LL : ChainLetters N) {q : ℕ} (J : Fin q → ℕ) (M : Fin q → WithTop ℤ)
    [Finite (Tx r LL)] :
    (Nat.card {x : Tx r LL // x ∈ sAll LL J M} : ℚ) = chainSum (r := r) LL J M := by sorry
