-- Prove2me | Theorems.hex_4c.hex_ed.Thm_Formalism_IndefR_NX_psiXi_isStdGeneric
-- name    : Formalism.IndefR.NX.psiXi_isStdGeneric
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:18:13.896478+00:00
-- url     : https://prove2.me/theorems/4ced858d-d7a5-428c-a571-3730e3d60803
-- title:
--   NX: psi Xi is Std Generic
-- statement:
--   The NX construction uses the psi Xi is Std Generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/XiNeZeroOfIsStdGeneric.lean#L59-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/XiNeZeroOfIsStdGeneric.lean#L59-L64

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
variable {ι : Type} [Fintype ι] (p : ι → ℕ) (r : ℕ)
variable {p r}

theorem Formalism.IndefR.NX.psiXi_isStdGeneric {K : Type} [Field K] (hp : ∀ x, (p x).Prime) (ξ : ∀ x, ZMod (p x))
    (θ : ∀ x, Multiplicative (ZMod (p x)) →* Kˣ) (hξ : 2 ≤ r → ∀ x, ξ x ≠ 0) (hθ : 2 ≤ r → ∀ x, θ x ≠ 1) :
    IsStdGeneric p r (psiXi p r ξ θ) := by sorry
