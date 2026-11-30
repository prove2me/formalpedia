-- Prove2me | Theorems.hex_b2.hex_cb.Thm_UpperTheory_trace_form_decomposition_CMDatum
-- name    : UpperTheory.trace_form_decomposition_CMDatum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:23:45.657041+00:00
-- url     : https://prove2.me/theorems/b2cb4dad-ebc6-442c-a67a-1c0605491b27
-- title:
--   Upper Theory: trace form decomposition CMDatum
-- statement:
--   The Upper Theory construction uses the trace form decomposition CMDatum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CMTraceForms/TraceFormDecompositionCMDatum.lean#L96-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CMTraceForms/TraceFormDecompositionCMDatum.lean#L96-L143

import Mathlib
import Definitions.hex_dc.hex_ba.Def_Development_AutomorphicArithmetic_CMTraceForms_Places
import Definitions.hex_c8.hex_a2.Def_Development_AutomorphicArithmetic_CMTraceForms_TraceFormDecompositionCMDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs Formalism.L2.Pj UpperTheory.Depth
open UpperTheory.TraceSumEquivalence

theorem UpperTheory.trace_form_decomposition_CMDatum :
    ∀ (E : Type) [Field E] [NumberField E] (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C], v.Integers O → ∀ [Algebra ℤ_[p] O] (e : ℤ_[p] ⊗[ℤ] 𝓞 E), e * e = e →
      Nonempty (Fin (Module.finrank ℤ_[p] (LinearMap.range (LinearMap.mulLeft ℤ_[p] e))) ≃ Emb (O := O) e) ∧ Nat.card (𝓞 E →+* O) = Module.finrank ℚ E := by sorry
