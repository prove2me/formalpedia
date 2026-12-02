-- Prove2me | Theorems.hex_88.hex_e6.Thm_UpperTheory_productLevelwise_of_alexanderWhitney
-- name    : UpperTheory.productLevelwise_of_alexanderWhitney
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:04:27.685141+00:00
-- url     : https://prove2.me/theorems/88e6985a-c791-5e6f-887b-085ff9b1b364
-- title:
--   Upper Theory: product Levelwise of alexander Whitney
-- statement:
--   The Upper Theory construction uses the product Levelwise of alexander Whitney property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ProductLevelwiseOfAlexanderWhitney.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ProductLevelwiseOfAlexanderWhitney.lean#L30-L43

import Mathlib
import Definitions.hex_5b.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceRes
import Definitions.hex_5f.hex_34.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsSectionRepresentingRelativeClass
import Definitions.hex_64.hex_fa.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsCupProductHomOfCocycleVanishingOnOpen
import Definitions.hex_58.hex_73.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RelativeCupProductRealizesProductOfRepresentativ
import Definitions.hex_e4.hex_02.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BijectiveIffTotalQuasiIsoOfTotalModels
import Definitions.hex_6f.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SupportDoubleComplexBotTotalModel
import Definitions.hex_89.hex_4f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RelativeCohomologyIsTotalModelOfImage
import Definitions.hex_56.hex_f4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SupportDoubleComplexIsAdmissible
import Definitions.hex_7c.hex_b8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RelativeCupProductLevelwiseCompat
import Definitions.hex_de.hex_02.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TotalExactOfColumnExact
import Definitions.hex_f0.hex_b5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ProductLevelwiseOfAlexanderWhitney
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut UpperTheory.Et.Prd

theorem UpperTheory.productLevelwise_of_alexanderWhitney :
    LeafAW → LeafPrdLevel := by sorry
