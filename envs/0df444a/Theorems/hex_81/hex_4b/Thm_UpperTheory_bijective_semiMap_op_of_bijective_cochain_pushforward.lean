-- Prove2me | Theorems.hex_81.hex_4b.Thm_UpperTheory_bijective_semiMap_op_of_bijective_cochain_pushforward
-- name    : UpperTheory.bijective_semiMap_op_of_bijective_cochain_pushforward
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:44:25.922265+00:00
-- url     : https://prove2.me/theorems/814b7255-7779-566b-884f-e77ef3ad3563
-- title:
--   Upper Theory: bijective semi Map op of bijective cochain pushforward
-- statement:
--   The Upper Theory construction uses the bijective semi Map op of bijective cochain pushforward property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/BijectiveSemiMapOpOfBijectiveCochainPushforward.lean#L14-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/BijectiveSemiMapOpOfBijectiveCochainPushforward.lean#L14-L43

import Definitions.hex_ae.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BconeDefs
import Definitions.hex_be.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsImageCocycleSemilinearSheafComplexMapStatement
import Definitions.hex_53.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafComplexSemilinearMapCompBijectiveStatement
import Definitions.hex_af.hex_dd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BijectiveSemiMapOpOfBijectiveCochainPushforward
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc

theorem UpperTheory.bijective_semiMap_op_of_bijective_cochain_pushforward :
    ∀ (R : Type) [CommRing R] (L B : Cx R) (ρ : SemiMap L B) (E : Spc) (n : ℤ), Function.Bijective (cpush ((chains ℤ).obj E) ρ.toZ n) → Function.Bijective (ρ.op.app E n) := by sorry
