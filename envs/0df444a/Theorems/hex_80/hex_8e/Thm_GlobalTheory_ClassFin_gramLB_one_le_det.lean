-- Prove2me | Theorems.hex_80.hex_8e.Thm_GlobalTheory_ClassFin_gramLB_one_le_det
-- name    : GlobalTheory.ClassFin.gramLB_one_le_det
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T11:11:32.469713+00:00
-- url     : https://prove2.me/theorems/808e602f-518f-46d1-8eb7-2b47dccb20ce
-- title:
--   Class Fin: gram LB one le det
-- statement:
--   The Class Fin construction uses the gram LB one le det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GramLeadingMinorLowerBoundIntegral.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GramLeadingMinorLowerBoundIntegral.lean#L23-L34

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_52.hex_57.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GramLeadingMinorLowerBoundIntegral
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

theorem GlobalTheory.ClassFin.gramLB_one_le_det {n : Type} [Fintype n] [DecidableEq n] {R : Matrix n n ℝ}
    (hR : R.PosSemidef) : 1 ≤ (R + 1).det := by sorry
