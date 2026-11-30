-- Prove2me | Theorems.hex_a8.hex_eb.Thm_GlobalTheory_LocGenVal_valuation_div_le_one_cofinite
-- name    : GlobalTheory.LocGenVal.valuation_div_le_one_cofinite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:44:25.703801+00:00
-- url     : https://prove2.me/theorems/a8ebd100-e57d-4e68-b2c8-a667b52faac4
-- title:
--   Loc Gen Val: valuation div le one cofinite
-- statement:
--   The Loc Gen Val construction uses the valuation div le one cofinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationDivLeOneCofinite.lean#L9-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationDivLeOneCofinite.lean#L9-L30

import Mathlib
import Definitions.hex_e8.hex_a5.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_DetIdeal
import Definitions.hex_61.hex_a4.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CMIdealValuations_ValuationLeOfEqAlgebraMap
import Definitions.hex_b5.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationDivLeOneCofinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LocGenVal

theorem GlobalTheory.LocGenVal.valuation_div_le_one_cofinite : ∀ (K : Type) [Field K] [NumberField K] (I : FractionalIdeal (𝓞 K)⁰ K) (u : K),
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ p ∉ S, ∀ a : K, Formalism.L2.LamCM.IsLocGen p a I → u ≠ 0 →
      p.valuation K (a / u) ≤ 1 := by sorry
