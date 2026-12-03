-- Prove2me | Theorems.hex_6b.hex_1f.Thm_GlobalTheory_MemLoc_GaussCore_gauss_l
-- name    : GlobalTheory.MemLoc.GaussCore.gauss_l
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:30:18.628775+00:00
-- url     : https://prove2.me/theorems/6b1f2761-374a-58de-8c5f-e45e7d757d2d
-- title:
--   Gauss Core: gauss l
-- statement:
--   The Gauss Core construction uses the gauss l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowNorm.lean#L114-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowNorm.lean#L114-L131

import Mathlib
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_f5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjective
import Definitions.hex_82.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormExtensionAcrisStatement
import Definitions.hex_e9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisNormOfNonzeroStatement
import Definitions.hex_6b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisGaussNormEventuallyMonomialStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_52.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowNorm
import Theorems.hex_ec.hex_fd.Thm_GlobalTheory_GaussSlope_gauss_l

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.GaussCore
variable {l : ℕ} [Fact l.Prime]
set_option allowUnsafeReducibility true
attribute [local irreducible] Per.Acris Per.Bcris

theorem GlobalTheory.MemLoc.GaussCore.gauss_l (r : ℝ) (hr : 0 ≤ r) :
    (⨆ n : ℕ, ‖(((((l : ℕ) : Per.Ainf l).coeff n).untilt : Per.OC l) : ℂ_[l])‖ ^
      ((1 : ℝ) / (l : ℝ) ^ n) * r ^ n) = r := by sorry
