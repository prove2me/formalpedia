-- Prove2me | Theorems.hex_55.hex_a0.Thm_UpperTheory_Cb_Kun_phi_surj
-- name    : UpperTheory.Cb.Kun.phi_surj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:34.24566+00:00
-- url     : https://prove2.me/theorems/55a03a3c-ea60-585e-8b18-bad3eea8e77f
-- title:
--   Kun: phi surj
-- statement:
--   The Kun construction uses the phi surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BicechCohomologyKunnethDecomposition.lean#L493-L522
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BicechCohomologyKunnethDecomposition.lean#L493-L522

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.PD
open scoped TensorProduct
open UpperTheory UpperTheory.Cb UpperTheory.Cb.Kun
variable {k : Type} [Field k] {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
  {E E' E'' : Type} [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E'] [AddCommGroup E''] [Module k E'']

theorem UpperTheory.Cb.Kun.phi_surj [Fintype ι] [Fintype κ] (μ : E →ₗ[k] E' →ₗ[k] E'') (A : Finset ι → Submodule k E)
    (B : Finset κ → Submodule k E') (hA : ∀ s t, s.Nonempty → s ⊆ t → A s ≤ A t)
    (hB : ∀ s t, s.Nonempty → s ⊆ t → B s ≤ B t) (n : ℤ) (z : Finset ι × Finset κ → E'')
    (hz : z ∈ bicechC μ A B n) : ∃ t ∈ Tn (grC A hA) (grC B hB) (n + 2), phi μ A B t = z := by sorry
