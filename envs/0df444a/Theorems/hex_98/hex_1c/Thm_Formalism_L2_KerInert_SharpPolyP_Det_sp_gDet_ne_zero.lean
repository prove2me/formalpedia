-- Prove2me | Theorems.hex_98.hex_1c.Thm_Formalism_L2_KerInert_SharpPolyP_Det_sp_gDet_ne_zero
-- name    : Formalism.L2.KerInert.SharpPolyP.Det.sp_gDet_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:31:54.482715+00:00
-- url     : https://prove2.me/theorems/981cda28-0afa-527d-b05c-0856260356d3
-- title:
--   Det: sp g Det ne zero
-- statement:
--   The Det construction uses the sp g Det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L132-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L132-L152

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

theorem Formalism.L2.KerInert.SharpPolyP.Det.sp_gDet_ne_zero (he : Function.Injective e) (hn : 0 < n) : gDet (K := K) e ≠ 0 := by sorry
