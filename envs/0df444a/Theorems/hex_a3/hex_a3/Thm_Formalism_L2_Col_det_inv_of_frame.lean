-- Prove2me | Theorems.hex_a3.hex_a3.Thm_Formalism_L2_Col_det_inv_of_frame
-- name    : Formalism.L2.Col.det_inv_of_frame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:41:48.834163+00:00
-- url     : https://prove2.me/theorems/a3a33409-4f35-5706-b480-c8815ba3cb14
-- title:
--   Col: det inv of frame
-- statement:
--   The Col construction uses the det inv of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L303-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L303-L306

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial Formalism.L2.DIV
open Formalism.REAL (fockF)
open Formalism.GradedWeylDivisibility (blockAct)
open scoped ComplexOrder Pointwise
variable {E K : Type} [Field E] [Field K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.det_inv_of_frame (G o : Matrix (Fin n) (Fin n) ℂ) (h : oᴴ * G * o = 1) :
    (G⁻¹).det = ((‖o.det‖ ^ 2 : ℝ) : ℂ) := by sorry
