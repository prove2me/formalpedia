-- Prove2me | Theorems.hex_b6.hex_02.Thm_GlobalTheory_finite_quotient_jacobson_of_finite_residueField
-- name    : GlobalTheory.finite_quotient_jacobson_of_finite_residueField
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:03:27.552825+00:00
-- url     : https://prove2.me/theorems/b602d93a-feb9-4d4d-8ae1-3f07855dec7d
-- title:
--   Global Theory: finite quotient jacobson of finite residue Field
-- statement:
--   The Global Theory construction uses the finite quotient jacobson of finite residue Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsUnitMulSubMemJacobsonOfFiniteResidueFiel.lean#L8-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsUnitMulSubMemJacobsonOfFiniteResidueFiel.lean#L8-L44

import Mathlib
import Definitions.hex_b9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BinQuadRepresentsUnitOfFiniteReduced
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_64.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitMulSubMemJacobsonOfFiniteResidueFiel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.finite_quotient_jacobson_of_finite_residueField (O : Type) [CommRing O] [IsLocalRing O]
    [Finite (IsLocalRing.ResidueField O)] (A : Type) [CommRing A] [Algebra O A]
    [Module.Finite O A] : Finite (A ⧸ (⊥ : Ideal A).jacobson) := by sorry
