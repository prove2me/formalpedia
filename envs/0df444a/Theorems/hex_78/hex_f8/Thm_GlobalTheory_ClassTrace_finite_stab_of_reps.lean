-- Prove2me | Theorems.hex_78.hex_f8.Thm_GlobalTheory_ClassTrace_finite_stab_of_reps
-- name    : GlobalTheory.ClassTrace.finite_stab_of_reps
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:10:58.666021+00:00
-- url     : https://prove2.me/theorems/78f86bce-4ebc-537e-8302-285f6e324f14
-- title:
--   Class Trace: finite stab of reps
-- statement:
--   The Class Trace construction uses the finite stab of reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteStabOfReps.lean#L184-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteStabOfReps.lean#L184-L201

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_a7.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteStabOfReps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Bridge
open GlobalTheory GlobalTheory.ClassTrace
variable {O Γ Hf P : Type} [CommRing O] [Group Γ] [Group Hf] [AddCommGroup P] [Module O P]
  (ι : Γ →* Hf) (J : Subgroup Hf) (lam : J →* Oˣ) (ρ : Representation O Γ P)
variable {C W : Type} [Field C] [AddCommGroup W] [Module C W] {e : O →+* C}

theorem GlobalTheory.ClassTrace.finite_stab_of_reps {I : Type} {y : I → Hf} (hy : IsReps ι J y) (hfin : ∀ i, Finite (stab ι J (y i)))
    (x : Hf) : Finite (stab ι J x) := by sorry
