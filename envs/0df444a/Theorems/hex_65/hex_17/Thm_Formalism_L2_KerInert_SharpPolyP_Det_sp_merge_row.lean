-- Prove2me | Theorems.hex_65.hex_17.Thm_Formalism_L2_KerInert_SharpPolyP_Det_sp_merge_row
-- name    : Formalism.L2.KerInert.SharpPolyP.Det.sp_merge_row
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:26:56.070513+00:00
-- url     : https://prove2.me/theorems/65176b86-95c1-50c2-914a-32a908e42472
-- title:
--   Det: sp merge row
-- statement:
--   The Det construction uses the sp merge row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L154-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L154-L166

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
variable {n : ℕ} (e : Fin n × Fin n → σ)
variable {e}

theorem Formalism.L2.KerInert.SharpPolyP.Det.sp_merge_row [DecidableEq σ] (he : Function.Injective e) (α s s' : Fin n) :
    degreeOf (e (α, s)) (rename (fun u => if u = e (α, s') then e (α, s) else u) (gDet (K := K) e)) ≤ 1 := by sorry
