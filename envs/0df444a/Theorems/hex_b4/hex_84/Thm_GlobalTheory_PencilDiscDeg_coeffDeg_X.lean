-- Prove2me | Theorems.hex_b4.hex_84.Thm_GlobalTheory_PencilDiscDeg_coeffDeg_X
-- name    : GlobalTheory.PencilDiscDeg.coeffDeg_X
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:57:15.766584+00:00
-- url     : https://prove2.me/theorems/b484cc82-954e-5747-8175-0ae94c1bcbe5
-- title:
--   Pencil Disc Deg: coeff Deg X
-- statement:
--   The Pencil Disc Deg construction uses the coeff Deg X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalDegreePencilLineDiscriminantLe.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalDegreePencilLineDiscriminantLe.lean#L35-L38

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_18.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapLine
import Definitions.hex_c3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreePencilLineDiscriminantLe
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
open MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory.HSChoice GlobalTheory.PencilDisc
open GlobalTheory GlobalTheory.PencilDiscDeg
variable {F : Type} [Field F] {σ : Type}

theorem GlobalTheory.PencilDiscDeg.coeffDeg_X : CoeffDeg 0 (Polynomial.X : Polynomial (MvPolynomial σ F)) := by sorry
