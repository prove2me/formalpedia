-- Prove2me | Theorems.hex_bb.hex_4d.Thm_GlobalTheory_nat_mul_add_le_pow
-- name    : GlobalTheory.nat_mul_add_le_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:41:03.372638+00:00
-- url     : https://prove2.me/theorems/bb4d0df2-d12b-4445-ab05-d5d4f43b71cc
-- title:
--   Global Theory: nat mul add le pow
-- statement:
--   The Global Theory construction uses the nat mul add le pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZetaSeriesHigherTermsMemLPowBreuilKisin.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZetaSeriesHigherTermsMemLPowBreuilKisin.lean#L14-L21

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulMemMMOfEqLphiUAdd
import Definitions.hex_ba.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPhiModuleLatticeOfAdicSeriesPrimePowTermsStatement
import Definitions.hex_61.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulConnectionSeriesTermMemLatticeStatement
import Definitions.hex_88.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsXPowSmulEqPrimePowSmulPhiModuleStatement
import Definitions.hex_fc.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZetaSeriesHigherTermsMemLPowBreuilKisin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open PowerSeries GlobalTheory.BK

theorem GlobalTheory.nat_mul_add_le_pow {l : ℕ} (hl : 2 ≤ l) (n : ℕ) : n * l + l ≤ l ^ (n + 1) := by sorry
