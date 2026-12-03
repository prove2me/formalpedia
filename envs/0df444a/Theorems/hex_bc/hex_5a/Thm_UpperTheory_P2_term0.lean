-- Prove2me | Theorems.hex_bc.hex_5a.Thm_UpperTheory_P2_term0
-- name    : UpperTheory.P2.term0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T03:48:07.71735+00:00
-- url     : https://prove2.me/theorems/bc5a4e3b-e84b-549e-aa32-2a95ab06e4b0
-- title:
--   P2: term0
-- statement:
--   The P2 construction uses the term0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoCore.lean#L230-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoCore.lean#L230-L235

import Definitions.hex_29.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingExistsUniqueAdditiveExact
import Definitions.hex_7f.hex_44.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingCupPullback
import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupHypercohomologyPullbackStatement
import Definitions.hex_b3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupProductGradedCommStatement
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupUnitAndPrimitiveRootClassesStatement
import Definitions.hex_13.hex_06.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
open UpperTheory UpperTheory.P2
variable {q : ℕ} [NeZero q]
variable {E X W₁ W₂ : Spc} (π : X ⟶ E) (f₁ : W₁ ⟶ X) (f₂ : W₂ ⟶ X)

theorem UpperTheory.P2.term0 {E X : Spc} (hX : Inv q X) (π : X ⟶ E) (ξ : Ht q X 2 1) (k : ℕ) (hk : k = 0) {N I N' I' : ℤ}
    (a : Ht q E N I) (h1 : N + 2 * (k : ℤ) = N') (h2 : I + (k : ℤ) = I') (h3 : N = N') (h4 : I = I') :
    (cup q (pull _ π _ _ a) (cpow q ξ k)).cast h1 h2 = pull _ π _ _ (a.cast h3 h4) := by sorry
