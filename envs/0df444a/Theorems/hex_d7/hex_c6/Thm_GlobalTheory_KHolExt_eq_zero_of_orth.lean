-- Prove2me | Theorems.hex_d7.hex_c6.Thm_GlobalTheory_KHolExt_eq_zero_of_orth
-- name    : GlobalTheory.KHolExt.eq_zero_of_orth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:48:08.046503+00:00
-- url     : https://prove2.me/theorems/d7c66a8b-af89-5dd1-ae71-9b51868bb07d
-- title:
--   KHol Ext: eq zero of orth
-- statement:
--   The KHol Ext construction uses the eq zero of orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoefExtendsHolomorphically.lean#L190-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoefExtendsHolomorphically.lean#L190-L232

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_ac.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoefExtendsHolomorphically
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.KHolExt
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.KHolExt.eq_zero_of_orth (φ : C(KG ε, ℂ))
    (h : ∀ p : C(KG ε, ℂ), Sep ε p → ∫ k, p k * φ k ∂(muK ε) = 0) : φ = 0 := by sorry
