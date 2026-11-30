-- Prove2me | Theorems.hex_d5.hex_79.Thm_GlobalTheory_ClassCount_vecMul_mem_of_pairings_le
-- name    : GlobalTheory.ClassCount.vecMul_mem_of_pairings_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:44:13.86884+00:00
-- url     : https://prove2.me/theorems/d57955e3-171d-596a-a198-552f07d09d9b
-- title:
--   Class Count: vec Mul mem of pairings le
-- statement:
--   The Class Count construction uses the vec Mul mem of pairings le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFinsetSelfDualClassesHerm.lean#L327-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFinsetSelfDualClassesHerm.lean#L327-L338

import Mathlib
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
import Definitions.hex_91.hex_45.Def_ReciprocityTheory_SemistableReduction_LatTest
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetSelfDualClassesHerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Module Submodule ReciprocityTheory.MultiplicativeHeights ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg dE)
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open GlobalTheory.ClassCount
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {r : ℕ}
open BoundedBasis

theorem GlobalTheory.ClassCount.vecMul_mem_of_pairings_le {G : Matrix (Fin r) (Fin r) K} (hG : G.det ≠ 0)
    {L L' : Submodule (𝓞 K) (Fin r → K)} {v w : Fin r → Fin r → K}
    (hint : ∀ x ∈ L, ∀ k, IsIntegral ℤ (herm G x (v k))) (hw : LinearIndependent K w)
    (hgram : gramOf G v = gramOf G w) (h : pairings G L v ≤ pairings G L' w) (c : Fin r → K)
    (hc : c ᵥ* Matrix.of v ∈ L) : c ᵥ* Matrix.of w ∈ L' := by sorry
