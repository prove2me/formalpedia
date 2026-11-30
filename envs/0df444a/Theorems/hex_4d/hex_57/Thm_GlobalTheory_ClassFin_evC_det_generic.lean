-- Prove2me | Theorems.hex_4d.hex_57.Thm_GlobalTheory_ClassFin_evC_det_generic
-- name    : GlobalTheory.ClassFin.evC_det_generic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:16:32.131843+00:00
-- url     : https://prove2.me/theorems/4d5710f8-e2e6-518c-82b0-874dbe00af4b
-- title:
--   Class Fin: ev C det generic
-- statement:
--   The Class Fin construction uses the ev C det generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsClosedImageSLUnderGeneratingInvariants.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsClosedImageSLUnderGeneratingInvariants.lean#L20-L26

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsClosedImageSLUnderGeneratingInvariants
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
open MvPolynomial
variable {ι : Type}

theorem GlobalTheory.ClassFin.evC_det_generic [Fintype ι] [DecidableEq ι] (y : Matrix ι ι ℂ) :
    evC (Matrix.of fun i j : ι => (X (i, j) : MvPolynomial (ι × ι) ℂ)).det y = y.det := by sorry
