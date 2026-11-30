-- Prove2me | Theorems.hex_4a.hex_8e.Thm_Formalism_IndefR_NX_U_ne_bot
-- name    : Formalism.IndefR.NX.U_ne_bot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:52:55.740999+00:00
-- url     : https://prove2.me/theorems/4a8e09e9-d373-5935-bab9-9bf08509b1d8
-- title:
--   NX: U ne bot
-- statement:
--   The NX construction uses the U ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/XiNeZeroOfIsStdGeneric.lean#L124-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/XiNeZeroOfIsStdGeneric.lean#L124-L134

import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
import Theorems.hex_24.hex_cd.Thm_Formalism_L2_NExpTied_U_ne_bot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}

theorem Formalism.IndefR.NX.U_ne_bot (N : NData R H what₂) (hr : 2 ≤ R.r) (k : Fin 2) (v : N.PlG k) : U N ≠ ⊥ := by sorry
