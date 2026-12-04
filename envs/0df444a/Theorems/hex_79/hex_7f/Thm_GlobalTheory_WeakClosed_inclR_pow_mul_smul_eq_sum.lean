-- Prove2me | Theorems.hex_79.hex_7f.Thm_GlobalTheory_WeakClosed_inclR_pow_mul_smul_eq_sum
-- name    : GlobalTheory.WeakClosed.inclR_pow_mul_smul_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:49:45.344915+00:00
-- url     : https://prove2.me/theorems/797f75ca-e016-543d-83b5-728626f1f1a4
-- title:
--   Weak Closed: incl R pow mul smul eq sum
-- statement:
--   The Weak Closed construction uses the incl R pow mul smul eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowInclRSmulMem.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowInclRSmulMem.lean#L17-L31

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
import Definitions.hex_36.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordsOneTmulSmul
import Definitions.hex_9f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerRootPowIdealsTendstoZeroWeakTopStatement
import Definitions.hex_c4.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowInclRSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WeakClosed
open scoped Topology PowerSeries.WithPiTopology
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.WeakClosed

theorem GlobalTheory.WeakClosed.inclR_pow_mul_smul_eq_sum {l : ℕ} [Fact l.Prime] {LL : FinExt l} {M : Type} [AddCommGroup M]
    [Module (RW LL) M] {ι : Type} [Fintype ι] [DecidableEq ι]
    (bO : Module.Basis ι ℤ_[l] ↥(OL LL)) (x : Ainf l) (k : ℕ) (z : RA LL) (y : M) :
    inclR LL (((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] x : RA LL) ^ k * z) • y =
      ∑ α, ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] inclW l (x ^ k * TensorProduct.equivFinsuppOfBasisLeft bO z α) : RW LL) •
        ((bO α ⊗ₜ[ℤ_[l]] (1 : WCb l) : RW LL) • y) := by sorry
