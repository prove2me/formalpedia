-- Prove2me | Theorems.hex_9c.hex_c4.Thm_GlobalTheory_ClassFin_FibreDescent_exists_fg_rtr
-- name    : GlobalTheory.ClassFin.FibreDescent.exists_fg_rtr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:53:23.645725+00:00
-- url     : https://prove2.me/theorems/9cc4a8dd-9159-4c75-be0a-a0fb2111406f
-- title:
--   Fibre Descent: exists fg rtr
-- statement:
--   The Fibre Descent construction uses the exists fg rtr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsComplexPolyBlockDiagPartOfFibreConst.lean#L57-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsComplexPolyBlockDiagPartOfFibreConst.lean#L57-L77

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_05.hex_48.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EvalComplexPolyEqZeroOnRatZariskiClosureStatement
import Definitions.hex_b3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatZariskiClosurePointsIsGroupStatement
import Definitions.hex_7b.hex_94.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAutStableSLMatrixGroupImageBlockDiagPart
import Definitions.hex_90.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_BlockDiagPartOfRatIdempotentOneAndMulOfTriangula
import Definitions.hex_f8.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsMultiplierDescendBlockDiagPartOfRatIdempotStatement
import Definitions.hex_39.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsComplexPolyBlockDiagPartOfFibreConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.FibreDescent
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]

theorem GlobalTheory.ClassFin.FibreDescent.exists_fg_rtr (f : MvPolynomial (ι × ι) ℂ) :
    ∃ V : Submodule ℂ (MvPolynomial (ι × ι) ℂ), V.FG ∧ ∀ g, rtr g f ∈ V := by sorry
