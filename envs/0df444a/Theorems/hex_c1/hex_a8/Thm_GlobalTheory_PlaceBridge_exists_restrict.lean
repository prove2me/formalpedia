-- Prove2me | Theorems.hex_c1.hex_a8.Thm_GlobalTheory_PlaceBridge_exists_restrict
-- name    : GlobalTheory.PlaceBridge.exists_restrict
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:15:20.663594+00:00
-- url     : https://prove2.me/theorems/c1a8f3bb-1c4d-5137-9d2f-4336f8602ad8
-- title:
--   Place Bridge: exists restrict
-- statement:
--   The Place Bridge construction uses the exists restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalAdjoinRange.lean#L228-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalAdjoinRange.lean#L228-L241

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Theorems.hex_40.hex_af.Thm_Formalism_FrobeniusOrbits_Galois_exists_restrict
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
open GlobalTheory GlobalTheory.PlaceBridge
variable {l : ℕ} [Fact l.Prime]
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {j : Ω →+* PadicAlgCl l}

theorem GlobalTheory.PlaceBridge.exists_restrict (hA : ∀ x, x ∈ A ↔ ‖j x‖ ≤ 1) (τ : Loc.GQ l)
    (h : ∀ x : E, τ (j (algebraMap E Ω x)) = j (algebraMap E Ω x)) :
    ∃ g ∈ Dec (F := E) A, ∀ x, τ (j x) = j (g x) := by sorry
