-- Prove2me | Theorems.hex_52.hex_d8.Thm_GlobalTheory_ScalLeft_relJac_of_scalar
-- name    : GlobalTheory.ScalLeft.relJac_of_scalar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:40:37.18604+00:00
-- url     : https://prove2.me/theorems/52d83864-af45-517b-8b9e-b933fbf9d6d0
-- title:
--   Scal Left: rel Jac of scalar
-- statement:
--   The Scal Left construction uses the rel Jac of scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialLeft.lean#L143-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialLeft.lean#L143-L148

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_f3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ScalLeft
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α β : Type} [Fintype α] [Fintype β] [LinearOrder β]
  {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {c : α → β → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
  {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.ScalLeft.relJac_of_scalar (f : ∀ i, (Σ j, c i j) ≃ m i) (ρ : Representation ℂ (Levi k m) W)
    (Φ : Levi k m → ℂ) (hρ : ∀ g w, ρ g w = Φ g • w) (y : ∀ i, Levi k (c i))
    (x : Jacquet ρ (relUnip k f)) :
    relJac f ρ y x = ((((relDeltaHalf k c y)⁻¹ : ℂˣ) : ℂ) * Φ (relEmb k f y)) • x := by sorry
