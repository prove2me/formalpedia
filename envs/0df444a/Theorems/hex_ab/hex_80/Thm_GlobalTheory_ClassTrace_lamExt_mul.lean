-- Prove2me | Theorems.hex_ab.hex_80.Thm_GlobalTheory_ClassTrace_lamExt_mul
-- name    : GlobalTheory.ClassTrace.lamExt_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:01:52.076646+00:00
-- url     : https://prove2.me/theorems/ab80327d-1378-5b2c-ac98-7df8f06a9f93
-- title:
--   Class Trace: lam Ext mul
-- statement:
--   The Class Trace construction uses the lam Ext mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteStabOfReps.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteStabOfReps.lean#L39-L46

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

theorem GlobalTheory.ClassTrace.lamExt_mul (x : Hf) (k : J) : lamExt J lam (x * k) = lamExt J lam x * (lam k : O) := by sorry
