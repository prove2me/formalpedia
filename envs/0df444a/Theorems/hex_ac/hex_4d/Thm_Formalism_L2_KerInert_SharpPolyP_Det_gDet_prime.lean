-- Prove2me | Theorems.hex_ac.hex_4d.Thm_Formalism_L2_KerInert_SharpPolyP_Det_gDet_prime
-- name    : Formalism.L2.KerInert.SharpPolyP.Det.gDet_prime
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:27:14.109988+00:00
-- url     : https://prove2.me/theorems/ac4d7bdd-9538-50c9-8436-4f67e5c8cbc0
-- title:
--   Det: g Det prime
-- statement:
--   The Det construction uses the g Det prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L288-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L288-L288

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

theorem Formalism.L2.KerInert.SharpPolyP.Det.gDet_prime (he : Function.Injective e) (hn : 0 < n) : Prime (gDet (K := K) e) := by sorry
