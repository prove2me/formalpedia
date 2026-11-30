-- Prove2me | Theorems.hex_8f.hex_c1.Thm_GlobalTheory_ClassCount_range_le_pairings
-- name    : GlobalTheory.ClassCount.range_le_pairings
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:44:11.927135+00:00
-- url     : https://prove2.me/theorems/8fc19d17-d98a-5b27-8954-ceb5d43ee048
-- title:
--   Class Count: range le pairings
-- statement:
--   The Class Count construction uses the range le pairings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFinsetSelfDualClassesHerm.lean#L316-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFinsetSelfDualClassesHerm.lean#L316-L325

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

theorem GlobalTheory.ClassCount.range_le_pairings {G : Matrix (Fin r) (Fin r) K} {L : Submodule (𝓞 K) (Fin r → K)}
    {v : Fin r → Fin r → K} (hv : ∀ i, v i ∈ L) {A : Matrix (Fin r) (Fin r) (𝓞 K)}
    (hA : gramOf G v = A.map (algebraMap (𝓞 K) K)) :
    LinearMap.range A.vecMulLinear ≤ pairings G L v := by sorry
