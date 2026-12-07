-- Prove2me | Theorems.hex_81.hex_0c.Thm_GlobalTheory_TriBasis_apply_eq_zero_of_supported
-- name    : GlobalTheory.TriBasis.apply_eq_zero_of_supported
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:15:47.979429+00:00
-- url     : https://prove2.me/theorems/810cb9ed-0038-561c-b1a6-78c141a779ec
-- title:
--   Tri Basis: apply eq zero of supported
-- statement:
--   The Tri Basis construction uses the apply eq zero of supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TriangularSystemMonomialProductsBasis.lean#L70-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TriangularSystemMonomialProductsBasis.lean#L70-L77

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TriangularSystemMonomialProductsBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.TriBasis
variable {σ : Type} {R : Type} [CommRing R]

theorem GlobalTheory.TriBasis.apply_eq_zero_of_supported {i : ℕ} {a : MvPolynomial ℕ R}
    (ha : a ∈ MvPolynomial.supported R (Set.Iio i)) {β : ℕ →₀ ℕ} (hβ : β ∈ a.support)
    {j : ℕ} (hj : i ≤ j) : β j = 0 := by sorry
