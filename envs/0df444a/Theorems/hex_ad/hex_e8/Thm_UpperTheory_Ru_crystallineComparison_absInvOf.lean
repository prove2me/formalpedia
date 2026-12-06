-- Prove2me | Theorems.hex_ad.hex_e8.Thm_UpperTheory_Ru_crystallineComparison_absInvOf
-- name    : UpperTheory.Ru.crystallineComparison.absInvOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T17:48:24.801832+00:00
-- url     : https://prove2.me/theorems/ade87eec-78a8-5587-9ab3-4160bf9a164d
-- title:
--   crystalline Comparison: abs Inv Of
-- statement:
--   The crystalline Comparison construction uses the abs Inv Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/PhiAIter.lean#L142-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/PhiAIter.lean#L142-L174

import Definitions.hex_54.hex_98.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_PhiAZero
import Definitions.hex_ba.hex_c3.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TorsionOfVec
import Definitions.hex_d7.hex_d7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NatCastQb
import Definitions.hex_91.hex_8b.Def_Development_AutomorphicArithmetic_EtaleIdempotents_GaloisEquivariantTensorDescentOfPrimePowerUnits
import Definitions.hex_53.hex_de.Def_Development_AutomorphicArithmetic_EtaleIdempotents_IntegersResidueEqZeroOfNotIsUnit
import Definitions.hex_3c.hex_ac.Def_Development_AutomorphicArithmetic_EtaleIdempotents_CrisFrobeniusIterateEvalEtaleFamily
import Definitions.hex_6b.hex_8b.Def_Development_AutomorphicArithmetic_EtaleIdempotents_GaloisActionEvalEtaleFamilyExistsDenominator
import Definitions.hex_07.hex_65.Def_Development_AutomorphicArithmetic_EtaleIdempotents_EvalEtaleFamilyMemLimitOfReduced
import Definitions.hex_b1.hex_51.Def_Development_AutomorphicArithmetic_EtaleIdempotents_IntegersResidueEqThetaCoeffPowOfTeichmuller
import Definitions.hex_3e.hex_2b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_PhiAIter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison TensorProduct GlobalTheory.LogCris DividedPowers
open UpperTheory.Ru.crystallineComparison

theorem UpperTheory.Ru.crystallineComparison.absInvOf :
    UpperTheory.Ru.crystallineComparison.AbsInvOf := by sorry
