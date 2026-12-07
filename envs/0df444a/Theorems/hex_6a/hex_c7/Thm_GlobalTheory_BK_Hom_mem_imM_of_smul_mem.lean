-- Prove2me | Theorems.hex_6a.hex_c7.Thm_GlobalTheory_BK_Hom_mem_imM_of_smul_mem
-- name    : GlobalTheory.BK.Hom.mem_imM_of_smul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:18:36.814597+00:00
-- url     : https://prove2.me/theorems/6ac7a22a-6985-50ba-8c28-85cbd180ed4f
-- title:
--   Hom: mem im M of smul mem
-- statement:
--   The Hom construction uses the mem im M of smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CokernelTorsionFreeOfBoundedLeftInverse.lean#L92-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CokernelTorsionFreeOfBoundedLeftInverse.lean#L92-L144

import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_f6.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BddOfMemLdivSet
import Definitions.hex_3b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokernelTorsionFreeOfBoundedLeftInverse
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
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Hom
open GlobalTheory.BK.TorsFree
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fact l.Prime]
  {P : PhiMod O K l e a ι} {Q : PhiMod O K l e a κ}

theorem GlobalTheory.BK.Hom.mem_imM_of_smul_mem (F : Hom P Q)
    (hg : ∀ τ, ∃ (Y : Matrix ι κ K⟦X⟧) (g : K⟦X⟧), (∀ i j, Y i j ∈ A O K) ∧ (∃ n, ‖coeff n g‖ = 1) ∧
      Y * F.mat τ = g • (1 : Matrix ι ι K⟦X⟧))
    (hl : ∀ τ, (1 : K⟦X⟧) ∈ F.ldivSet τ) {v : Vec K a κ} (hv : v ∈ Q.M) {f : K⟦X⟧}
    (hf0 : f ≠ 0) (hfv : f • v ∈ F.imM) : v ∈ F.imM := by sorry
