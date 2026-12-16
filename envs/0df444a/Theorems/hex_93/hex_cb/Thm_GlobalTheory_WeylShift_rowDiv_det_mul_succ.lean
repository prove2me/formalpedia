-- Prove2me | Theorems.hex_93.hex_cb.Thm_GlobalTheory_WeylShift_rowDiv_det_mul_succ
-- name    : GlobalTheory.WeylShift.rowDiv_det_mul_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T13:55:11.436168+00:00
-- url     : https://prove2.me/theorems/93cbe276-abd6-5324-b7ed-5001368353d6
-- title:
--   Weyl Shift: row Div det mul succ
-- statement:
--   The Weyl Shift construction uses the row Div det mul succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemWeylLatticeAddIffDetPowMul.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemWeylLatticeAddIffDetPowMul.lean#L53-L61

import Mathlib
import Definitions.hex_1d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamGApply
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_02.hex_ed.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_WeylRowDivStable
import Definitions.hex_eb.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemWeylLatticeAddIffDetPowMul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.GradedWeylDivisibility MvPolynomial
open GlobalTheory.FrameRead
open GlobalTheory GlobalTheory.WeylShift
variable (R : Type) [CommRing R]

theorem GlobalTheory.WeylShift.rowDiv_det_mul_succ (n : ℕ) (a b : Fin n) (j : ℕ) (g : MvPolynomial (Fin n × Fin n) R) :
    rowDiv R a b (j + 1) (detPol R n * g) =
      detPol R n * rowDiv R a b (j + 1) g + (if a = b then detPol R n * rowDiv R a b j g else 0) := by sorry
