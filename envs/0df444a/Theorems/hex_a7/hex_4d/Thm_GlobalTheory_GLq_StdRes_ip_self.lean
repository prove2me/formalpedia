-- Prove2me | Theorems.hex_a7.hex_4d.Thm_GlobalTheory_GLq_StdRes_ip_self
-- name    : GlobalTheory.GLq.StdRes.ip_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:17:19.167404+00:00
-- url     : https://prove2.me/theorems/a74d3dad-53ee-5e48-b5cc-c58c20e8e7b2
-- title:
--   Std Res: ip self
-- statement:
--   The Std Res construction uses the ip self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIrreducibleHarishChandraOfStdTraceNeZero.lean#L170-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIrreducibleHarishChandraOfStdTraceNeZero.lean#L170-L178

import Mathlib
import Definitions.hex_e3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLiftOfMemKO
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_bc.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionCharacterRestrictionDecomp
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocity
import Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
import Definitions.hex_07.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleHarishChandraOfStdTraceNeZero
import Theorems.hex_67.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticLatticeForms_ip_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.StdRes
open GlobalTheory.GLq GlobalTheory.LevelType Formalism.MainNotions.ArithmeticCylinders
open scoped Classical

theorem GlobalTheory.GLq.StdRes.ip_self {G : Type} [Group G] [Fintype G] {α : G → ℂ} (hα : IsIrr α) : ip α α = 1 := by sorry
