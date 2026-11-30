-- Prove2me | Theorems.hex_4e.hex_ae.Thm_GlobalTheory_ClassFin_corner_mul_corner
-- name    : GlobalTheory.ClassFin.corner_mul_corner
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:30:45.143871+00:00
-- url     : https://prove2.me/theorems/4eaeda3b-b4c8-41eb-a0b0-f34907f3ef72
-- title:
--   Class Fin: corner mul corner
-- statement:
--   The Class Fin construction uses the corner mul corner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRatLinearParamBlockDiagKernel.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRatLinearParamBlockDiagKernel.lean#L10-L15

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneAddSmulMemOfSqZeroStatement
import Definitions.hex_76.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatProjectorOfAutStableMatricesStatement
import Definitions.hex_5e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatLinearParamBlockDiagKernel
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
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.corner_mul_corner {A : Type} [Ring A] (E x y : A) (hE : E * E = E)
    (hx : E * x * (1 - E) = x) (hy : E * y * (1 - E) = y) : x * y = 0 := by sorry
