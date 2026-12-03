-- Prove2me | Theorems.hex_b2.hex_52.Thm_Formalism_L2_DIV_span_inf_ker_of_flat
-- name    : Formalism.L2.DIV.span_inf_ker_of_flat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:32:07.205842+00:00
-- url     : https://prove2.me/theorems/b25267ac-50c3-503d-8162-175e03e37724
-- title:
--   DIV: span inf ker of flat
-- statement:
--   The DIV construction uses the span inf ker of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/TiedLemmas.lean#L73-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/TiedLemmas.lean#L73-L130

import Mathlib
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open TensorProduct Formalism.BasicNotions.Rows
variable {O R W : Type} [CommRing O] [CommRing R] [Algebra O R] [AddCommGroup W] [Module O W] [Module R W]
  [IsScalarTower O R W]

theorem Formalism.L2.DIV.span_inf_ker_of_flat [Module.Flat O R] (M : Submodule O W)
    (hinj : Function.Injective (M.subtype.liftBaseChange R))
    (p : W →ₗ[R] W) (hp : ∀ x ∈ M, p x ∈ M) :
    Submodule.span R ((M ⊓ LinearMap.ker (p.restrictScalars O) : Submodule O W) : Set W) =
      Submodule.span R (M : Set W) ⊓ LinearMap.ker p := by sorry
