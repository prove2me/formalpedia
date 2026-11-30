-- Prove2me | Theorems.hex_71.hex_8f.Thm_GlobalTheory_UCls_Det_galoisAut_mem_adelicCompletionIntegral
-- name    : GlobalTheory.UCls.Det.galoisAut_mem_adelicCompletionIntegral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:49:01.194858+00:00
-- url     : https://prove2.me/theorems/718f39be-9a41-4638-8e00-3edb8d1140eb
-- title:
--   Det: galois Aut mem adelic Completion Integral
-- statement:
--   The Det construction uses the galois Aut mem adelic Completion Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisAutMemAdelicCompletionIntegral.lean#L192-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisAutMemAdelicCompletionIntegral.lean#L192-L201

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_fa.hex_54.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_SmulBasisMemHatIff
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_dc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisAutMemAdelicCompletionIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Det
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.UCls.Det.galoisAut_mem_adelicCompletionIntegral (c : E ≃ₐ[F] E) {a : RA F E} (ha : a ∈ hat1 F {x : E | IsIntegral ℤ x}) :
    sg _ c a ∈ hat1 F {x : E | IsIntegral ℤ x} := by sorry
