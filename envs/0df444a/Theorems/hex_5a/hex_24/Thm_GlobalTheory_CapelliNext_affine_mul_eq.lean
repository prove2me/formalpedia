-- Prove2me | Theorems.hex_5a.hex_24.Thm_GlobalTheory_CapelliNext_affine_mul_eq
-- name    : GlobalTheory.CapelliNext.affine_mul_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T22:59:19.929456+00:00
-- url     : https://prove2.me/theorems/5a24b5ae-8d82-5fda-91e2-c707dd7f3904
-- title:
--   Capelli Next: affine mul eq
-- statement:
--   The Capelli Next construction uses the affine mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftedCapelliDeterminantSubleadingCoeffTrace.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftedCapelliDeterminantSubleadingCoeffTrace.lean#L15-L28

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_73.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftedCapelliDeterminantSubleadingCoeffTrace
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open GlobalTheory GlobalTheory.CapelliNext
open Finset
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem GlobalTheory.CapelliNext.affine_mul_eq (d : ℕ) (p q : A) (c : ℕ → A) (u : ℂ) :
    (u • p + q) * (∑ i ∈ range (d + 1), u ^ i • c i)
      = ∑ i ∈ range (d + 1 + 1), u ^ i • shiftCoeff d p q c i := by sorry
