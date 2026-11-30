-- Prove2me | Theorems.hex_62.hex_95.Thm_UpperTheory_congruence_subgroup_eq_diagonal_unipotent_lower_iwahori
-- name    : UpperTheory.congruence_subgroup_eq_diagonal_unipotent_lower_iwahori
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:38:56.385324+00:00
-- url     : https://prove2.me/theorems/6295f869-19f4-5922-98a3-b812ca6fd819
-- title:
--   Upper Theory: congruence subgroup eq diagonal unipotent lower iwahori
-- statement:
--   The Upper Theory construction uses the congruence subgroup eq diagonal unipotent lower iwahori property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/CongruenceSubgroupEqDiagonalUnipotentLowerIwahor.lean#L25-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/CongruenceSubgroupEqDiagonalUnipotentLowerIwahor.lean#L25-L48

import Mathlib
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_c8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivDetCharacterOfIrreducibleRankLeOne
import Definitions.hex_ae.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityNormalizedBorelJacquetUn
import Definitions.hex_58.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CongruenceSubgroupEqDiagonalUnipotentLowerIwahor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel

theorem UpperTheory.congruence_subgroup_eq_diagonal_unipotent_lower_iwahori :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N : ℕ) (γ : (ValueGroupWithZero k)ˣ) (hγ : γ ≤ 1),
    ∀ g ∈ GlobalTheory.CentralExponent.cong (Fin N) γ hγ, ∃ d : Fin N → kˣ, (∀ i, valuation k ((d i : k) - 1) < γ) ∧
      ∃ x ∈ unipB k (Fin N), ∃ c ∈ GlobalTheory.SmGL.IwahoriOnto.lowerInt k (Fin N), g = diagT k (Fin N) d * x * c := by sorry
