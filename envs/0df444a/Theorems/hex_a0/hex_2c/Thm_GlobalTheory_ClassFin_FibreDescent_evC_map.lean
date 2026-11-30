-- Prove2me | Theorems.hex_a0.hex_2c.Thm_GlobalTheory_ClassFin_FibreDescent_evC_map
-- name    : GlobalTheory.ClassFin.FibreDescent.evC_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:52:19.105804+00:00
-- url     : https://prove2.me/theorems/a02c6032-9d26-4bc2-97d9-56c3b65c3b15
-- title:
--   Fibre Descent: ev C map
-- statement:
--   The Fibre Descent construction uses the ev C map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsComplexPolyBlockDiagPartOfFibreConst.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsComplexPolyBlockDiagPartOfFibreConst.lean#L51-L53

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
omit [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.ClassFin.FibreDescent.evC_map (p : MvPolynomial (ι × ι) ℚ) (y : Matrix ι ι ℂ) :
    evC (MvPolynomial.map (algebraMap ℚ ℂ) p) y = ev p y := by sorry
