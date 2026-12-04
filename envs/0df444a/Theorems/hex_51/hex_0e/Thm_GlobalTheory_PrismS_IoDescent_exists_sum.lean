-- Prove2me | Theorems.hex_51.hex_0e.Thm_GlobalTheory_PrismS_IoDescent_exists_sum
-- name    : GlobalTheory.PrismS.IoDescent.exists_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:55:23.345565+00:00
-- url     : https://prove2.me/theorems/510ec3dc-5123-5159-96dc-53ef3370c7b0
-- title:
--   Io Descent: exists sum
-- statement:
--   The Io Descent construction uses the exists sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWachInclusionPowerSeriesIntoOneTmulAinf.lean#L87-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWachInclusionPowerSeriesIntoOneTmulAinf.lean#L87-L99

import Mathlib
import Definitions.hex_88.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbWInjective
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_79.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachInclusionPowerSeriesIntoOneTmulAinf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Prism GlobalTheory.PrismS
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PrismS GlobalTheory.PrismS.IoDescent
variable {Z O A : Type} [CommRing Z] [CommRing O] [CommRing A] [Algebra Z O] [Algebra Z A]

theorem GlobalTheory.PrismS.IoDescent.exists_sum {W C : Type} [CommRing W] [CommRing C] (F : W →+* O ⊗[Z] A) (θ : A →+* C) (g : W →+* C)
    {n : ℕ} (z u : Fin n → W) (hz : ∀ i, ∃ a, F (z i) = (1 : O) ⊗ₜ[Z] a ∧ θ a = g (z i))
    (hu : ∀ i, ∃ a, F (u i) = (1 : O) ⊗ₜ[Z] a ∧ θ a = g (u i)) :
    ∃ a, F (∑ i, z i * u i) = (1 : O) ⊗ₜ[Z] a ∧ θ a = g (∑ i, z i * u i) := by sorry
