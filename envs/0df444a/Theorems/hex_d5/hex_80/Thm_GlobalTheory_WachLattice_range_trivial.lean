-- Prove2me | Theorems.hex_d5.hex_80.Thm_GlobalTheory_WachLattice_range_trivial
-- name    : GlobalTheory.WachLattice.range_trivial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:41:54.010223+00:00
-- url     : https://prove2.me/theorems/d5806cff-9ac7-59e1-9fa2-799175a269c8
-- title:
--   Wach Lattice: range trivial
-- statement:
--   The Wach Lattice construction uses the range trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitOfOneTmul.lean#L237-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitOfOneTmul.lean#L237-L274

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
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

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
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} {PS : Obj l ↥(OL K)} (ioH : Hom PS (ainfObj K))

theorem GlobalTheory.WachLattice.range_trivial (BS : GlobalTheory.Published.BhattScholzeCrystallineLattices) {T : Type} [AddCommGroup T] [Module ℤ_[l] T]
    {ρ : ↥(GK K) → (T →ₗ[ℤ_[l]] T)} {E : FCrys l ↥(OL K)}
    {j : E.M (ainfObj K) →ₛₗ[(inclW l).comp (ainfId K).toRingHom] (WCb l ⊗[ℤ_[l]] T)}
    (H : Realises K E (ainfObj K) (ainfId K) T ρ j) (hρ : ∀ g x, ρ g x = x) {d : ℕ}
    (b : Module.Basis (Fin d) ℤ_[l] T) (y : WCb l ⊗[ℤ_[l]] T) :
    (∃ x : E.M PS, y = j (E.tr ioH x)) ↔
      ∃ t : Fin d → PS.A, y = ∑ i, inclW l (ainfId K (ioH.f (t i))) ⊗ₜ[ℤ_[l]] b i := by sorry
