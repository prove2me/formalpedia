-- Prove2me | Theorems.hex_7b.hex_14.Thm_Formalism_L2_KerInert_SharpPolyP_Det_sp_gDet_irreducible
-- name    : Formalism.L2.KerInert.SharpPolyP.Det.sp_gDet_irreducible
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:31:51.674137+00:00
-- url     : https://prove2.me/theorems/7b14de98-38c4-5d51-961b-d62327ebe0a2
-- title:
--   Det: sp g Det irreducible
-- statement:
--   The Det construction uses the sp g Det irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L232-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L232-L286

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

theorem Formalism.L2.KerInert.SharpPolyP.Det.sp_gDet_irreducible (he : Function.Injective e) (hn : 0 < n) : Irreducible (gDet (K := K) e) := by sorry
