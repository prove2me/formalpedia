-- Prove2me | Theorems.hex_5b.hex_60.Thm_GlobalTheory_WachLattice_kappa_map
-- name    : GlobalTheory.WachLattice.kappa_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:41:48.600731+00:00
-- url     : https://prove2.me/theorems/5b60620a-383e-5ec6-99c6-8271c66a4ed7
-- title:
--   Wach Lattice: kappa map
-- statement:
--   The Wach Lattice construction uses the kappa map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitOfOneTmul.lean#L290-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitOfOneTmul.lean#L290-L298

import Mathlib
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_91.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInterStatement
import Definitions.hex_7e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWittTiltLatticeTensorCancelStatement
import Definitions.hex_c3.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittTwistInvariantBasisChangeStatement
import Definitions.hex_f3.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachPrismOverIntegersStatement
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_2e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalValueLocalPrismAinfWittTensorStatement
import Definitions.hex_26.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdicCoordinatesOfBasisModPStatement
import Definitions.hex_4c.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBaseChangeLatticeOfBasisAfterExtensionStatement
import Definitions.hex_33.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsUnitMatrixOfPowSmulSpanInvertStatement
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProjectiveOfFreeLatticeOverFiniteFreeRingStatement
import Definitions.hex_5e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitOfOneTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Prism
open GlobalTheory GlobalTheory.WachLattice
variable {Z O W RW T T' : Type} [CommRing Z] [CommRing O] [CommRing W] [CommRing RW] [Algebra Z W] [Algebra O RW]
  [AddCommGroup T] [Module Z T] [Module O T] [AddCommGroup T'] [Module Z T'] [Module O T'] (c : W →+* RW)

theorem GlobalTheory.WachLattice.kappa_map (κ : W ⊗[Z] T ≃+ RW ⊗[O] T) (hκ : ∀ w t, κ (w ⊗ₜ t) = c w ⊗ₜ t)
    (κ' : W ⊗[Z] T' ≃+ RW ⊗[O] T') (hκ' : ∀ w t, κ' (w ⊗ₜ t) = c w ⊗ₜ t)
    (σ : W →ₗ[Z] W) (σ' : RW →ₗ[O] RW) (hσ : ∀ w, σ' (c w) = c (σ w))
    (f : T →ₗ[Z] T') (f' : T →ₗ[O] T') (hf : ∀ t, f' t = f t) (y : W ⊗[Z] T) :
    κ' (TensorProduct.map σ f y) = TensorProduct.map σ' f' (κ y) := by sorry
