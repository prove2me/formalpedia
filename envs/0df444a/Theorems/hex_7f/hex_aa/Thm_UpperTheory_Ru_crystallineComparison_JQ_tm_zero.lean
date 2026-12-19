-- Prove2me | Theorems.hex_7f.hex_aa.Thm_UpperTheory_Ru_crystallineComparison_JQ_tm_zero
-- name    : UpperTheory.Ru.crystallineComparison.JQ.tm_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T16:58:33.658463+00:00
-- url     : https://prove2.me/theorems/7faa31a0-1cae-56dc-abef-3b49c2837c78
-- title:
--   JQ: tm zero
-- statement:
--   The JQ construction uses the tm zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/AdmissibleOfPiDecomposition.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/AdmissibleOfPiDecomposition.lean#L86-L90

import Definitions.hex_74.hex_bf.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NilToPhiAlt
import Definitions.hex_37.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_AdmissibleSequenceExact
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelOfMem
import Definitions.hex_65.hex_3f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AdmissibleOfPiDecomposition
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_4f.hex_f4.Thm_Formalism_LFunctionChainParameters_LChain6_Chi8_tm_zero
import Theorems.hex_b0.hex_29.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_tm_zero__b029b2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst TensorProduct Module Matrix
open UpperTheory.Gal.crystallineComparison UpperTheory.Ru.crystallineComparison GlobalTheory.CrysSubRep
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison UpperTheory.Ru.crystallineComparison.JQ
variable {F G B : Type} [Field F] [Group G] [AddCommGroup B] [Module F B] (σ : G → End F B) {L : Type} [Field L] [Algebra F L]
  {X Y Z : Type} [AddCommGroup X] [Module L X] [Module F X] [IsScalarTower F L X]
  [AddCommGroup Y] [Module L Y] [Module F Y] [IsScalarTower F L Y]
  [AddCommGroup Z] [Module L Z] [Module F Z] [IsScalarTower F L Z]

theorem UpperTheory.Ru.crystallineComparison.JQ.tm_zero (x : X ⊗[F] B) : tm (F := F) (B := B) (0 : X →ₗ[L] Y) x = 0 := by sorry
