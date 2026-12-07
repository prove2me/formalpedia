-- Prove2me | Theorems.hex_4e.hex_d7.Thm_P2M_GlobalTheory_BKGal_TaylorFil___smul_mem_FilD_4d3fcfa56e2d
-- name    : P2M_GlobalTheory_BKGal_TaylorFil___smul_mem_FilD_4d3fcfa56e2d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:42.423536+00:00
-- url     : https://prove2.me/theorems/4ed763ab-b417-52e2-9dcc-14a0c502c569
-- title:
--   P2 M Global Theory BKGal Taylor Fil   smul mem Fil D 4d3fcfa56e2d: P2 M Global Theory BKGal Taylor Fil   smul mem Fil D 4d3fcfa56e2d
-- statement:
--   The P2 M Global Theory BKGal Taylor Fil   smul mem Fil D 4d3fcfa56e2d construction uses the P2 M Global Theory BKGal Taylor Fil   smul mem Fil D 4d3fcfa56e2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisToBcrisMemFiltrationOfLadicApprox.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisToBcrisMemFiltrationOfLadicApprox.lean#L15-L24

import Mathlib
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JMemFilPOfApprox
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_43.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisToBcrisMemFiltrationOfLadicApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.BKGal.XiFil GlobalTheory.BKGal.TaylorFil
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.TaylorFil
open GlobalTheory.Decompl
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_BKGal_TaylorFil___smul_mem_FilD_4d3fcfa56e2d (C : GlobalTheory.MemLoc.Core l) {n : ℤ} (a : ℤ_[l]) {β : Per.Bcris l}
    (h : C.ι β ∈ Per.FilD l n) : C.ι (a • β) ∈ Per.FilD l n := by sorry

alias «GlobalTheory».«BKGal».«TaylorFil».«ι_smul_mem_FilD» := P2M_GlobalTheory_BKGal_TaylorFil___smul_mem_FilD_4d3fcfa56e2d
