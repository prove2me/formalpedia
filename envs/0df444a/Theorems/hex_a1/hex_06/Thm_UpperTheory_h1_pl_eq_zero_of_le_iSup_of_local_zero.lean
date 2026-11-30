-- Prove2me | Theorems.hex_a1.hex_06.Thm_UpperTheory_h1_pl_eq_zero_of_le_iSup_of_local_zero
-- name    : UpperTheory.h1_pl_eq_zero_of_le_iSup_of_local_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T23:29:20.798041+00:00
-- url     : https://prove2.me/theorems/a106d327-d5cc-5a9c-a5ca-9f15bead3fb7
-- title:
--   Upper Theory: h1 pl eq zero of le i Sup of local zero
-- statement:
--   The Upper Theory construction uses the h1 pl eq zero of le i Sup of local zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/H1PlEqZeroOfLeISupOfLocalZero.lean#L77-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/H1PlEqZeroOfLeISupOfLocalZero.lean#L77-L101

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_d3.hex_f7.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsMayerVietorisConnectingExact
import Definitions.hex_8a.hex_25.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TwistedSectionEqNsmulGeneratorOfConnected
import Definitions.hex_6c.hex_db.Def_Development_EtaleCohomology_EtaleTrace_LocalSplitting_Cover2
import Definitions.hex_7d.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_LeafAffCoverVanishPfEmpty
import Definitions.hex_d6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyNegativeVanishingDegreeZeroStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_4c.hex_2a.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_H1PlEqZeroOfLeISupOfLocalZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GroundTheory.FunctionField UpperTheory.Et.Sel LateralTheory.E.E4
open scoped TensorProduct

theorem UpperTheory.h1_pl_eq_zero_of_le_iSup_of_local_zero :
    ∀ (q : ℕ) [NeZero q] (X : Scheme.{0}) [IsIntegral X], Nonempty (Prim q Γ(X, ⊤)) → IsUnit (q : Γ(X, ⊤)) → ∀ (n : ℕ) (U : Fin n → X.Opens) (V : X.Opens), V ≤ ⨆ i, U i → ∀ x : Ht q (sch.obj X) 1 1, (∀ i, pl q 1 (U i).ι 1 x = 0) → pl q 1 V.ι 1 x = 0 := by sorry
