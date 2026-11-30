-- Prove2me | Theorems.hex_95.hex_a2.Thm_GlobalTheory_HerrClass_mem_of_gen
-- name    : GlobalTheory.HerrClass.mem_of_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:34:42.389184+00:00
-- url     : https://prove2.me/theorems/95a206c4-8814-503b-87c5-6b0ad48ef97d
-- title:
--   Herr Class: mem of gen
-- statement:
--   The Herr Class construction uses the mem of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/T2SpaceLocalLatticeRepresentationSpace.lean#L441-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/T2SpaceLocalLatticeRepresentationSpace.lean#L441-L454

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HerrClass
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.HerrClass.mem_of_gen {act : GQ l →* (PadicComplex l ≃+* PadicComplex l)} {χ : GQ l →* ℚ_[l]ˣ}
    (ha : IsActC act) (hχ : IsCyc χ) (K : FinExt l) {j : ℕ} (hj : Lev l j)
    {G' : Type} [Group G'] [TopologicalSpace G'] (e : G' →* GQ l) (he : Topology.IsInducing e)
    (U : Subgroup G') (hU : IsClosed (U : Set G')) (hH : ∀ h ∈ Hinf K, ∃ u ∈ U, e u = h)
    (g : G') (hgU : g ∈ U) (hg : IsGen χ K j (e g)) (σ : G') (hσ : e σ ∈ Gj K j) : σ ∈ U := by sorry
