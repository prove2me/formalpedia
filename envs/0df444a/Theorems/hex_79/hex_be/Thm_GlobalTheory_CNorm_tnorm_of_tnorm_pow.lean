-- Prove2me | Theorems.hex_79.hex_be.Thm_GlobalTheory_CNorm_tnorm_of_tnorm_pow
-- name    : GlobalTheory.CNorm.tnorm_of_tnorm_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:52:56.475906+00:00
-- url     : https://prove2.me/theorems/79bef7c2-6859-5951-a3c5-17b123be35a4
-- title:
--   CNorm: tnorm of tnorm pow
-- statement:
--   The CNorm construction uses the tnorm of tnorm pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsNormFromBaseChangeOfPowFinrankCyclic.lean#L114-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsNormFromBaseChangeOfPowFinrankCyclic.lean#L114-L188

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_70.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AlgebraMapNormTensorEqProdConjugatesStatement
import Definitions.hex_ea.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorExistsOfGaloisFixedStatement
import Definitions.hex_fc.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_Hilbert90BaseChangeStatement
import Definitions.hex_eb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsNormFromBaseChangeOfPowFinrankCyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm
open LocStep

theorem GlobalTheory.CNorm.tnorm_of_tnorm_pow : ∀ (F M E K : Type) [Field F] [CharZero F] [Field M] [Field E] [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E] [FiniteDimensional F E] [IsGalois F E] [Field K] [Algebra F K], IsCyclic (E ≃ₐ[F] E) → ∀ a : F, a ≠ 0 → TNorm F E K (a ^ Module.finrank M E) → TNorm F M K a := by sorry
