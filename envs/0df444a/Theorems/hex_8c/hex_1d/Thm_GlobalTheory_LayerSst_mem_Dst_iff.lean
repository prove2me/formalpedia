-- Prove2me | Theorems.hex_8c.hex_1d.Thm_GlobalTheory_LayerSst_mem_Dst_iff
-- name    : GlobalTheory.LayerSst.mem_Dst_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:20:05.276483+00:00
-- url     : https://prove2.me/theorems/8c1d82b3-3a6c-5176-a73b-ab454bc36611
-- title:
--   Layer Sst: mem Dst iff
-- statement:
--   The Layer Sst construction uses the mem Dst iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSemistableLatticeInMatrixAlgebraLayer.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSemistableLatticeInMatrixAlgebraLayer.lean#L31-L41

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_2d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonModel
import Definitions.hex_4e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BhattScholzeCoefficientsOfPadicIntLattices
import Definitions.hex_55.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalDstOfIsSst
import Definitions.hex_70.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemistableLatticeInMatrixAlgebraLayer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.LayerSst
open Module
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {K : FinExt l}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ_[l] (V i)]
  {V' : Type} [AddCommGroup V'] [Module ℚ_[l] V']
  {ρ : ∀ i, Representation ℚ_[l] ↥(GK K) (V i)} {ρ' : Representation ℚ_[l] ↥(GK K) V'}
  {E : V' ≃ₗ[ℚ_[l]] (∀ i, V i)}
  (hE : ∀ g x i, E (ρ' g x) i = ρ i g (E x i))
include hE

theorem GlobalTheory.LayerSst.mem_Dst_iff (x : V' ⊗[ℚ_[l]] Bst P) :
    x ∈ Dst P ρ' ↔ ∀ i, GlobalTheory.BlockSum.tensComp E (Bst P) x i ∈ Dst P (ρ i) := by sorry
