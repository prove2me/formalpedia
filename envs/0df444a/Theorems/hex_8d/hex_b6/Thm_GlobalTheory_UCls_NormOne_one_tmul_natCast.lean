-- Prove2me | Theorems.hex_8d.hex_b6.Thm_GlobalTheory_UCls_NormOne_one_tmul_natCast
-- name    : GlobalTheory.UCls.NormOne.one_tmul_natCast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:02:14.435133+00:00
-- url     : https://prove2.me/theorems/8db6d96c-fb13-5ddd-af4d-d228bc3ffa71
-- title:
--   Norm One: one tmul nat Cast
-- statement:
--   The Norm One construction uses the one tmul nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleQuadraticExistsUnitEqMulSg.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleQuadraticExistsUnitEqMulSg.lean#L76-L78

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_70.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentIsUnitOneAddOrSubAdele
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_04.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleQuadraticExistsUnitEqMulSg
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

theorem GlobalTheory.UCls.NormOne.one_tmul_natCast (d : ℕ) :
    ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (d : E) : RA F E) = d := by sorry
