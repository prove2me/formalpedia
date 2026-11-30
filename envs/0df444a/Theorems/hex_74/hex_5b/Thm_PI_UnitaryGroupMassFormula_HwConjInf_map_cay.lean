-- Prove2me | Theorems.hex_74.hex_5b.Thm_PI_UnitaryGroupMassFormula_HwConjInf_map_cay
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.map_cay
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:42:36.284377+00:00
-- url     : https://prove2.me/theorems/745b9943-3f94-4818-ab3b-36d186be661e
-- title:
--   Hw Conj Inf: map cay
-- statement:
--   The Hw Conj Inf construction uses the map cay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/DensityFirstBound.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/DensityFirstBound.lean#L47-L50

import Definitions.hex_5f.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_CayMulConjTranspose
import Definitions.hex_6b.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensitySecondBound
import Definitions.hex_c6.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensityFirstBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Matrix
open scoped ComplexOrder
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
variable [IsCMField L]

theorem PI.UnitaryGroupMassFormula.HwConjInf.map_cay (b : Matrix (Fin n) (Fin n) L) (w : InfinitePlace L) :
    w.embedding.mapMatrix (cay (skewL b)) = cay (skewOf (zOf b) w) := by sorry
