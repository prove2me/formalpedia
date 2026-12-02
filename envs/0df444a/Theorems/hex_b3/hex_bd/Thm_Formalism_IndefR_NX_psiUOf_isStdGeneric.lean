-- Prove2me | Theorems.hex_b3.hex_bd.Thm_Formalism_IndefR_NX_psiUOf_isStdGeneric
-- name    : Formalism.IndefR.NX.psiUOf_isStdGeneric
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:49:52.613051+00:00
-- url     : https://prove2.me/theorems/b3bdc956-27f1-5245-9f85-4613b42d7a1f
-- title:
--   NX: psi UOf is Std Generic
-- statement:
--   The NX construction uses the psi UOf is Std Generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/XiNeZeroOfIsStdGeneric.lean#L146-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/XiNeZeroOfIsStdGeneric.lean#L146-L151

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

theorem Formalism.IndefR.NX.psiUOf_isStdGeneric (N : NData R H what₂) {K : Type} [Field K]
    (ξ : ∀ kv : (Σ k : Fin 2, N.PlG k), ZMod (H.g kv.1)) (θ : ∀ k : Fin 2, Multiplicative (ZMod (H.g k)) →* Kˣ)
    (hξ : 2 ≤ R.r → ∀ kv, ξ kv ≠ 0) (hθ : 2 ≤ R.r → ∀ k, θ k ≠ 1) :
    IsStdGeneric (fun kv : (Σ k : Fin 2, N.PlG k) => H.g kv.1) R.r (psiUOf N ξ θ) := by sorry
