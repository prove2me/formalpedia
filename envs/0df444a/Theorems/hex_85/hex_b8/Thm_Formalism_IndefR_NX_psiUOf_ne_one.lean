-- Prove2me | Theorems.hex_85.hex_b8.Thm_Formalism_IndefR_NX_psiUOf_ne_one
-- name    : Formalism.IndefR.NX.psiUOf_ne_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:05:09.397085+00:00
-- url     : https://prove2.me/theorems/85b86d01-4e03-50f7-a154-65433f989779
-- title:
--   NX: psi UOf ne one
-- statement:
--   The NX construction uses the psi UOf ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/XiNeZeroOfIsStdGeneric.lean#L153-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/XiNeZeroOfIsStdGeneric.lean#L153-L157

import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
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

theorem Formalism.IndefR.NX.psiUOf_ne_one (N : NData R H what₂) {K : Type} [Field K]
    (ξ : ∀ kv : (Σ k : Fin 2, N.PlG k), ZMod (H.g kv.1)) (θ : ∀ k : Fin 2, Multiplicative (ZMod (H.g k)) →* Kˣ)
    (hr : 2 ≤ R.r) (k : Fin 2) (v : N.PlG k) (hξ : ξ ⟨k, v⟩ ≠ 0) (hθ : θ k ≠ 1) : psiUOf N ξ θ ≠ 1 := by sorry
