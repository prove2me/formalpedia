-- Prove2me | Theorems.hex_81.hex_6d.Thm_Formalism_L2_KerInert_SharpPolyP_Det_sp_degreeOf_det_zero
-- name    : Formalism.L2.KerInert.SharpPolyP.Det.sp_degreeOf_det_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:27:15.395233+00:00
-- url     : https://prove2.me/theorems/816d0866-0f35-59b6-b115-6875572fed4a
-- title:
--   Det: sp degree Of det zero
-- statement:
--   The Det construction uses the sp degree Of det zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L42-L49

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SharpPolyP Formalism.L2.KerInert.SharpPolyP.Det
variable {K : Type*} [Field K] {σ : Type*}

theorem Formalism.L2.KerInert.SharpPolyP.Det.sp_degreeOf_det_zero {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m (MvPolynomial σ K)) (v : σ)
    (h : ∀ i j, degreeOf v (M i j) = 0) : degreeOf v M.det = 0 := by sorry
