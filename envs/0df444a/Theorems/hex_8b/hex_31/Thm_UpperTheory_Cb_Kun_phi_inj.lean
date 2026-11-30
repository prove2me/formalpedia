-- Prove2me | Theorems.hex_8b.hex_31.Thm_UpperTheory_Cb_Kun_phi_inj
-- name    : UpperTheory.Cb.Kun.phi_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:57.852879+00:00
-- url     : https://prove2.me/theorems/8b31ca4f-1ed9-4c07-8ef8-515621215d16
-- title:
--   Kun: phi inj
-- statement:
--   The Kun construction uses the phi inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BicechCohomologyKunnethDecomposition.lean#L404-L427
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BicechCohomologyKunnethDecomposition.lean#L404-L427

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

theorem UpperTheory.Cb.Kun.phi_inj [Fintype ι] [Fintype κ] (μ : E →ₗ[k] E' →ₗ[k] E'') (A : Finset ι → Submodule k E)
    (B : Finset κ → Submodule k E') (h : Disjoint₂ μ A B) : Function.Injective (phi μ A B) := by sorry
