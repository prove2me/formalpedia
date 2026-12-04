-- Prove2me | Theorems.hex_7d.hex_48.Thm_PositivityTheory_UnitarySelfGeneration_UnitProductCombination_totalDegree_linSubst_le
-- name    : PositivityTheory.UnitarySelfGeneration.UnitProductCombination.totalDegree_linSubst_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:28:05.772843+00:00
-- url     : https://prove2.me/theorems/7d483f15-708b-55d5-94a3-4892487efcd7
-- title:
--   Unit Product Combination: total Degree lin Subst le
-- statement:
--   The Unit Product Combination construction uses the total Degree lin Subst le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TotalDegreeLinSubstLe.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TotalDegreeLinSubstLe.lean#L23-L30

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_2b.hex_78.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TotalDegreeLinSubstLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt

theorem PositivityTheory.UnitarySelfGeneration.UnitProductCombination.totalDegree_linSubst_le {K : Type} [Field K] {B N n : ℕ} (M : Matrix (Fin N) (Fin n) K)
    (f : MvPolynomial (Fin B × Fin N) K) : (linSubst M f).totalDegree ≤ f.totalDegree := by sorry
