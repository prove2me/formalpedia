-- Prove2me | Theorems.hex_7c.hex_ef.Thm_GlobalTheory_CMTransference_exists_short_family
-- name    : GlobalTheory.CMTransference.exists_short_family
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T11:04:51.447903+00:00
-- url     : https://prove2.me/theorems/7cef5a50-e319-44da-acc5-cbdaa53fb414
-- title:
--   CMTransference: exists short family
-- statement:
--   The CMTransference construction uses the exists short family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmApproximationTransference.lean#L11-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmApproximationTransference.lean#L11-L70

import Mathlib
import Definitions.hex_ba.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CoveringRadiusStatement
import Definitions.hex_77.hex_87.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_Transference
import Definitions.hex_81.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BabaiCovering
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ConjugateConjugate
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMTransference
open NumberField Matrix Module Submodule ReciprocityTheory.MultiplicativeHeights ComplexConjugate

theorem GlobalTheory.CMTransference.exists_short_family {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V) (bd : ι → V)
    (hd : ∀ i j, inner ℝ (b i) (bd j) = if i = j then 1 else 0) (lam : ℝ) (hlam : 0 < lam)
    (hmin : ∀ x ∈ span ℤ (Set.range bd), x ≠ 0 → lam ≤ ‖x‖) :
    ∃ y : Fin (finrank ℝ V) → V, (∀ i, y i ∈ span ℤ (Set.range b)) ∧ LinearIndependent ℝ y ∧
      ∀ i, ‖y i‖ ≤ (finrank ℝ V : ℝ) ^ 2 / lam := by sorry
