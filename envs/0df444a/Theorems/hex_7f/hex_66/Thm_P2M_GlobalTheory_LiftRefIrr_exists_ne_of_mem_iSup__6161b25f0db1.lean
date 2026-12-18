-- Prove2me | Theorems.hex_7f.hex_66.Thm_P2M_GlobalTheory_LiftRefIrr_exists_ne_of_mem_iSup__6161b25f0db1
-- name    : P2M_GlobalTheory_LiftRefIrr_exists_ne_of_mem_iSup__6161b25f0db1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:29:18.074954+00:00
-- url     : https://prove2.me/theorems/7f66b2ec-1141-5216-ab7e-bd8916695134
-- title:
--   P2 M Global Theory Lift Ref Irr exists ne of mem i Sup  6161b25f0db1: P2 M Global Theory Lift Ref Irr exists ne of mem i Sup  6161b25f0db1
-- statement:
--   The P2 M Global Theory Lift Ref Irr exists ne of mem i Sup  6161b25f0db1 construction uses the P2 M Global Theory Lift Ref Irr exists ne of mem i Sup  6161b25f0db1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsotypicRealNonzero.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsotypicRealNonzero.lean#L21-L26

import Mathlib
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_4a.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroWild_bcd00ddcccd6dbbf
import Definitions.hex_37.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroSupport_dfb73a3cc2ec71f1
import Definitions.hex_9d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalAboveL
import Definitions.hex_a6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OverRowsAndMono
import Definitions.hex_80.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeSpacesOrthogonalOfClassSumInnerStatement
import Definitions.hex_56.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaIsotypicInjectiveStatement
import Definitions.hex_bb.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaIsotypicInnerNeZeroStatement
import Definitions.hex_2b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotypicRealNonzero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open ReciprocityTheory.Aut Formalism.AUTREP
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.TypeRec.factG
noncomputable section
open GlobalTheory GlobalTheory.LiftRefIrr

theorem P2M_GlobalTheory_LiftRefIrr_exists_ne_of_mem_iSup__6161b25f0db1 {M : Type} [AddCommGroup M] [Module ℂ M] {ι : Sort*} (p : ι → Submodule ℂ M)
    (ℓ : M →+ ℂ) {x : M} (hx : x ∈ ⨆ i, p i) (h : ℓ x ≠ 0) : ∃ i, ∃ y ∈ p i, ℓ y ≠ 0 := by sorry

alias «GlobalTheory».«LiftRefIrr».«exists_ne_of_mem_iSup'» := P2M_GlobalTheory_LiftRefIrr_exists_ne_of_mem_iSup__6161b25f0db1
