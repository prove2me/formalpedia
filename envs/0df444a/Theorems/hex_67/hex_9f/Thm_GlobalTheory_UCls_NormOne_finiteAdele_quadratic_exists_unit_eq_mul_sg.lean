-- Prove2me | Theorems.hex_67.hex_9f.Thm_GlobalTheory_UCls_NormOne_finiteAdele_quadratic_exists_unit_eq_mul_sg
-- name    : GlobalTheory.UCls.NormOne.finiteAdele_quadratic_exists_unit_eq_mul_sg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:02:37.870075+00:00
-- url     : https://prove2.me/theorems/679f45ea-7485-50d6-8eef-abecc470819d
-- title:
--   Norm One: finite Adele quadratic exists unit eq mul sg
-- statement:
--   The Norm One construction uses the finite Adele quadratic exists unit eq mul sg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleQuadraticExistsUnitEqMulSg.lean#L29-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleQuadraticExistsUnitEqMulSg.lean#L29-L73

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_70.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentIsUnitOneAddOrSubAdele
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_04.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleQuadraticExistsUnitEqMulSg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.NormOne
open NumberField IsDedekindDomain GlobalTheory.AdLat
open scoped TensorProduct nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]

theorem GlobalTheory.UCls.NormOne.finiteAdele_quadratic_exists_unit_eq_mul_sg (c : E ≃ₐ[F] E) (hcc : ∀ x, c (c x) = x)
    (hfix : ∀ x, c x = x → ∃ t : F, x = algebraMap F E t) (hc : c ≠ 1) (u : RA F E)
    (hu : u * sg (FiniteAdeleRing (𝓞 F) F) c u = 1) :
    ∃ x : (RA F E)ˣ, (x : RA F E) = u * sg (FiniteAdeleRing (𝓞 F) F) c x := by sorry
