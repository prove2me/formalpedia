-- Prove2me | Theorems.hex_83.hex_1c.Thm_GlobalTheory_GLFin_Inhab_smv_top_ne_bot
-- name    : GlobalTheory.GLFin.Inhab.smv_top_ne_bot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:44:23.934574+00:00
-- url     : https://prove2.me/theorems/831c702f-26bd-5a08-a92d-f695f2f5ba14
-- title:
--   Inhab: smv top ne bot
-- statement:
--   The Inhab construction uses the smv top ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsDirac.lean#L151-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsDirac.lean#L151-L157

import Mathlib
import Definitions.hex_19.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemL2OfSmoothVector
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjInvariantApproxIdentityRealLieSmoothin
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_1c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDirac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspQuot GlobalTheory.AutGrowth.ApproxId GlobalTheory.GLFin
open scoped ContDiff
open GlobalTheory GlobalTheory.GLFin GlobalTheory.GLFin.Inhab
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.GLFin.Inhab.smv_top_ne_bot (μ : Measure (GA E 1)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    smv μ (⊤ : Submodule ℂ (L2 (latticeGL E 1) μ)) ≠ ⊥ := by sorry
