-- Prove2me | Theorems.hex_cb.hex_77.Thm_GlobalTheory_PMon_Gauss_rpow_mul_rpow_one_sub_self
-- name    : GlobalTheory.PMon.Gauss.rpow_mul_rpow_one_sub_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:19:21.582488+00:00
-- url     : https://prove2.me/theorems/cb7734df-3dce-5b30-96ca-d5904ed99c83
-- title:
--   Gauss: rpow mul rpow one sub self
-- statement:
--   The Gauss construction uses the rpow mul rpow one sub self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonomialLtOfBoundedIntervalEnds.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonomialLtOfBoundedIntervalEnds.lean#L44-L45

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_6e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGaussGCTarget
import Definitions.hex_eb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisGaussNormEventuallyMonomial
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_25.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonomialLtOfBoundedIntervalEnds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Formalism.Per
open Filter Topology
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Gauss

theorem GlobalTheory.PMon.Gauss.rpow_mul_rpow_one_sub_self {a t : ℝ} (ha : 0 ≤ a) : a ^ t * a ^ (1 - t) = a := by sorry
