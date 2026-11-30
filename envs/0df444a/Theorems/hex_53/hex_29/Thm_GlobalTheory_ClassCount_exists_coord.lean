-- Prove2me | Theorems.hex_53.hex_29.Thm_GlobalTheory_ClassCount_exists_coord
-- name    : GlobalTheory.ClassCount.exists_coord
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:19:57.85596+00:00
-- url     : https://prove2.me/theorems/53292607-40a8-534e-a2ba-af62e35610c6
-- title:
--   Class Count: exists coord
-- statement:
--   The Class Count construction uses the exists coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFinsetSelfDualClassesHerm.lean#L56-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFinsetSelfDualClassesHerm.lean#L56-L68

import Mathlib
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
import Definitions.hex_91.hex_45.Def_ReciprocityTheory_SemistableReduction_LatTest
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetSelfDualClassesHerm
import Theorems.hex_65.hex_76.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_exists_coord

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
variable {K : Type} [Field K] [NumberField K] {r : ℕ}

theorem GlobalTheory.ClassCount.exists_coord {H G : Matrix (Fin r) (Fin r) ℂ} (hH : H.PosDef) (hG : G.IsHermitian)
    (hdet : G.det ≠ 0) (hmaj : H * G⁻¹ * H = G) :
    ∃ C D : Matrix (Fin r) (Fin r) ℂ, (∀ u, normSq (C *ᵥ u) = hq H u) ∧
      (∀ u, normSq (D *ᵥ u) = hq H u) ∧
      ∀ u w, star (C *ᵥ u) ⬝ᵥ (D *ᵥ w) = star u ⬝ᵥ (G *ᵥ w) := by sorry
