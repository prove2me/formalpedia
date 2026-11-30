-- Prove2me | Theorems.hex_d1.hex_f6.Thm_GlobalTheory_T_semilinearResolutionMap_cohomology_eq_zero_of_kill
-- name    : GlobalTheory.T.semilinearResolutionMap_cohomology_eq_zero_of_kill
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T01:32:47.788392+00:00
-- url     : https://prove2.me/theorems/d1f630b3-452e-4357-87c7-b90437b282cc
-- title:
--   T: semilinear Resolution Map cohomology eq zero of kill
-- statement:
--   The T construction uses the semilinear Resolution Map cohomology eq zero of kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearResolutionMapCohomologyEqZeroOfKillStatement.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearResolutionMapCohomologyEqZeroOfKillStatement.lean#L9-L13

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearResolutionMapCohomologyEqZeroOfKill
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_69.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrPreservesHomology
import Definitions.hex_65.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearResolutionMapCohomologyEqZeroOfKillStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.semilinearResolutionMap_cohomology_eq_zero_of_kill : ∀ (S R : Type) [CommRing S] [CommRing R] (F : Shv S) (G : Shv R) (δ : SemiMap (res S F) (res R G)), (∀ (U : Scheme.{0}) (a : Sec F U), δ.app U 0 (Sec.map (resι S F) a) = 0) → ∀ (E : Spc) (n : ℤ) (x : H S E F n), δ.op.app E n x = 0 := by sorry
