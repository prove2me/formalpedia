-- Prove2me | Theorems.hex_7a.hex_02.Thm_GlobalTheory_AutomorphicL2Pointwise_setIntegral_norm_rmul_le
-- name    : GlobalTheory.AutomorphicL2Pointwise.setIntegral_norm_rmul_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:28:30.69942+00:00
-- url     : https://prove2.me/theorems/7a0283bf-c7a5-5da1-a102-9f4a33b5f73b
-- title:
--   Automorphic L2 Pointwise: set Integral norm rmul le
-- statement:
--   The Automorphic L2 Pointwise construction uses the set Integral norm rmul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SetIntegralNormRmulLe.lean#L17-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SetIntegralNormRmulLe.lean#L17-L40

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set GlobalTheory.AutomorphicL2Unitary
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.AutomorphicL2Pointwise
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [DiscreteTopology Γ] {μ : Measure G}
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {f : G → ℂ}

theorem GlobalTheory.AutomorphicL2Pointwise.setIntegral_norm_rmul_le (F : L2 Γ μ) (y : G) {s : Set (Quot Γ)} (hs : quotMeasure Γ μ s ≠ ⊤) :
    ∫ q in s, ‖F (rmul Γ y q)‖ ∂quotMeasure Γ μ ≤
      (quotMeasure Γ μ).real s + ∫ q, ‖F q‖ ^ 2 ∂quotMeasure Γ μ := by sorry
