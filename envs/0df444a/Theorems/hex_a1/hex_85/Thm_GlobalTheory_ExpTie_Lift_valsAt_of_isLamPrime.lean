-- Prove2me | Theorems.hex_a1.hex_85.Thm_GlobalTheory_ExpTie_Lift_valsAt_of_isLamPrime
-- name    : GlobalTheory.ExpTie.Lift.valsAt_of_isLamPrime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T11:32:55.820328+00:00
-- url     : https://prove2.me/theorems/a185e8f3-2ca4-5af0-8672-7088de4ab70e
-- title:
--   Lift: vals At of is Lam Prime
-- statement:
--   The Lift construction uses the vals At of is Lam Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftWeightRhoEntryValues.lean#L24-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftWeightRhoEntryValues.lean#L24-L125

import Mathlib
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightCombinatorialDataULeUZero
import Definitions.hex_ad.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoEntryValues
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.ExpTie GlobalTheory.ExpTie.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpTie GlobalTheory.ExpTie.Lift
variable {D : D7}

theorem GlobalTheory.ExpTie.Lift.valsAt_of_isLamPrime : ∀ {D : Formalism.BasicNotions.D7} (L : Formalism.BasicNotions.SizeData₂ D) (j : Fin D.R.m) (τ : D.what₂.Tau),
    Formalism.IndefR.Bridge.IsLamPrime (GlobalTheory.ExpTie.Lift.lamL j τ) ((j : ℕ) + 1) τ → GlobalTheory.ExpTie.Lift.ValsAt L j τ := by sorry
