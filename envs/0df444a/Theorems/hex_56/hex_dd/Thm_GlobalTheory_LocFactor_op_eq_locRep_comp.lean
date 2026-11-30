-- Prove2me | Theorems.hex_56.hex_dd.Thm_GlobalTheory_LocFactor_op_eq_locRep_comp
-- name    : GlobalTheory.LocFactor.op_eq_locRep_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:32:14.805604+00:00
-- url     : https://prove2.me/theorems/56dde9da-01ac-5e47-aaeb-9204ebdc5b61
-- title:
--   Loc Factor: op eq loc Rep comp
-- statement:
--   The Loc Factor construction uses the op eq loc Rep comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLocalTranslationCompCommutingOperator.lean#L29-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLocalTranslationCompCommutingOperator.lean#L29-L58

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_01.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalTranslationCompCommutingOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GlobalTheory GlobalTheory.LocFactor
open GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.LocFactor.op_eq_locRep_comp (π : CuspSub E a) (w : HeightOneSpectrum (𝓞 E)) (o : Op E a) :
    ∃ (g : GL (Fin a) (w.adicCompletion E)) (T : Module.End ℂ π.V),
      (∀ h, T ∘ₗ π.locRep w h = π.locRep w h ∘ₗ T) ∧ π.op o = π.locRep w g ∘ₗ T := by sorry
