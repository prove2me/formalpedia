-- Prove2me | Theorems.hex_50.hex_f5.Thm_GlobalTheory_GLFin_Inhab_exists_isDirac
-- name    : GlobalTheory.GLFin.Inhab.exists_isDirac
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T02:44:59.641707+00:00
-- url     : https://prove2.me/theorems/50f5209b-58ce-53b5-b3ea-748debe76426
-- title:
--   Inhab: exists is Dirac
-- statement:
--   The Inhab construction uses the exists is Dirac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsDirac.lean#L55-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsDirac.lean#L55-L135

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

theorem GlobalTheory.GLFin.Inhab.exists_isDirac (μ : Measure (GA E a)) [μ.IsHaarMeasure] (U : Subgroup (GL (Fin a) (Af E)))
    (hUo : IsOpen (U : Set (GL (Fin a) (Af E)))) (hUc : IsCompact (U : Set (GL (Fin a) (Af E))))
    (N : Set (GL (Fin a) (Cinf E))) (hN : N ∈ 𝓝 1) : ∃ f, IsDirac μ U N f := by sorry
