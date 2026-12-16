-- Prove2me | Theorems.hex_91.hex_09.Thm_GlobalTheory_T_markedFormIndicatorValue_invariant_hostFixingAut
-- name    : GlobalTheory.T.markedFormIndicatorValue_invariant_hostFixingAut
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:40:05.20991+00:00
-- url     : https://prove2.me/theorems/9109cad2-2864-586e-adcc-6eec43be4aef
-- title:
--   T: marked Form Indicator Value invariant host Fixing Aut
-- statement:
--   The T construction uses the marked Form Indicator Value invariant host Fixing Aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MarkedFormIndicatorValueInvariantHostFixingAutStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MarkedFormIndicatorValueInvariantHostFixingAutStatement.lean#L8-L9

import Mathlib
import Definitions.hex_14.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkedFormIndicatorValueInvariantHostFixingAut
import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_50.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkedFormIndicatorValueInvariantHostFixingAutStatement
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.markedFormIndicatorValue_invariant_hostFixingAut : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (ψ lab : InvFun (𝓞 E)) (i : ℕ), IsTwInv H ψ → IsTwInv H lab → ∀ σ : 𝓞 E ≃+* 𝓞 E, σ H.w0 = H.w0 → ∀ (n : ℕ) (B : (Fin n → 𝓞 E) → (Fin n → 𝓞 E) → ℝ), markVal H.bar ψ lab i n (fun a b => B (fun j => σ (a j)) (fun j => σ (b j))) = markVal H.bar ψ lab i n B := by sorry
