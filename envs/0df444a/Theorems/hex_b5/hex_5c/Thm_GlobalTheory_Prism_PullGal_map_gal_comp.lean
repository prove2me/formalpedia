-- Prove2me | Theorems.hex_b5.hex_5c.Thm_GlobalTheory_Prism_PullGal_map_gal_comp
-- name    : GlobalTheory.Prism.PullGal.map_gal_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:16:56.557349+00:00
-- url     : https://prove2.me/theorems/b55c078d-2059-5229-9ead-8a32c0991705
-- title:
--   Pull Gal: map gal comp
-- statement:
--   The Pull Gal construction uses the map gal comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RealisesEtaleFCrystalPullbackGalois.lean#L94-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RealisesEtaleFCrystalPullbackGalois.lean#L94-L102

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_0c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealisesEtaleFCrystalPullbackGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.Prism GlobalTheory.Prism.PullGal
variable {l : ℕ} [hl : Fact l.Prime]
variable {T : Type} [AddCommGroup T] [Module ℤ_[l] T]

theorem GlobalTheory.Prism.PullGal.map_gal_comp (g g' : GQ l) (r r' : T →ₗ[ℤ_[l]] T) (x : WCb l ⊗[ℤ_[l]] T) :
    TensorProduct.map (galW l g).toLinearMap r (TensorProduct.map (galW l g').toLinearMap r' x) =
      TensorProduct.map (galW l (g * g')).toLinearMap (r ∘ₗ r') x := by sorry
