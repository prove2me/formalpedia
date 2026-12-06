-- Prove2me | Theorems.hex_7f.hex_e1.Thm_UpperTheory_integersResidue_eq_zero_of_not_isUnit
-- name    : UpperTheory.integersResidue_eq_zero_of_not_isUnit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:20:00.475296+00:00
-- url     : https://prove2.me/theorems/7fe18270-fa38-505e-905b-5089e4bd1907
-- title:
--   Upper Theory: integers Residue eq zero of not is Unit
-- statement:
--   The Upper Theory construction uses the integers Residue eq zero of not is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/IntegersResidueEqZeroOfNotIsUnit.lean#L6-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/IntegersResidueEqZeroOfNotIsUnit.lean#L6-L48

import Definitions.hex_55.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AbsInvOf
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
import Definitions.hex_53.hex_de.Def_Development_AutomorphicArithmetic_EtaleIdempotents_IntegersResidueEqZeroOfNotIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison TensorProduct GlobalTheory.LogCris DividedPowers UpperTheory.Ru.crystallineComparison

theorem UpperTheory.integersResidue_eq_zero_of_not_isUnit :
    ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : Res l K) (ϖ : OK l K), ¬ IsUnit ϖ → gRes r ϖ = 0 := by sorry
