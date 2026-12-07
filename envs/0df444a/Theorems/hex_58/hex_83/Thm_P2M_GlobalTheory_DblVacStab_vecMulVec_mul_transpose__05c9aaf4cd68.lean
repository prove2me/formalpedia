-- Prove2me | Theorems.hex_58.hex_83.Thm_P2M_GlobalTheory_DblVacStab_vecMulVec_mul_transpose__05c9aaf4cd68
-- name    : P2M_GlobalTheory_DblVacStab_vecMulVec_mul_transpose__05c9aaf4cd68
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:34:41.336484+00:00
-- url     : https://prove2.me/theorems/58832387-3dc9-568e-9080-f52eb53bdafe
-- title:
--   P2 M Global Theory Dbl Vac Stab vec Mul Vec mul transpose  05c9aaf4cd68: P2 M Global Theory Dbl Vac Stab vec Mul Vec mul transpose  05c9aaf4cd68
-- statement:
--   The P2 M Global Theory Dbl Vac Stab vec Mul Vec mul transpose  05c9aaf4cd68 construction uses the P2 M Global Theory Dbl Vac Stab vec Mul Vec mul transpose  05c9aaf4cd68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledVacuumLatticeStabilizerPreservesDoubledSp.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledVacuumLatticeStabilizerPreservesDoubledSp.lean#L16-L22

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_e0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromColsMemLatDbl
import Definitions.hex_8e.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertSphericalStabilizerPreservesLattice
import Definitions.hex_e9.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumLatticeStabilizerPreservesDoubledSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc GlobalTheory.DblVacEigen
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.DblVacStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_DblVacStab_vecMulVec_mul_transpose__05c9aaf4cd68 {m k : Type} [Fintype k] {R : Type} [CommRing R] (p : m → R) (q : k → R)
    (M : Matrix k k R) : Matrix.vecMulVec p q * Mᵀ = Matrix.vecMulVec p (M *ᵥ q) := by sorry

alias «GlobalTheory».«DblVacStab».«vecMulVec_mul_transpose'» := P2M_GlobalTheory_DblVacStab_vecMulVec_mul_transpose__05c9aaf4cd68
