-- Prove2me | Theorems.hex_5f.hex_27.Thm_GlobalTheory_MixedDiscriminantZeroSlot_mdisc_eq_zero_of_eq_zero
-- name    : GlobalTheory.MixedDiscriminantZeroSlot.mdisc_eq_zero_of_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:53:07.749937+00:00
-- url     : https://prove2.me/theorems/5f27349e-0ce8-5185-9b71-7b39447b67c6
-- title:
--   Mixed Discriminant Zero Slot: mdisc eq zero of eq zero
-- statement:
--   The Mixed Discriminant Zero Slot construction uses the mdisc eq zero of eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MdiscEqZeroOfEqZero.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MdiscEqZeroOfEqZero.lean#L13-L17

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_86.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MdiscEqZeroOfEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.MixedDiscriminantZeroSlot

theorem GlobalTheory.MixedDiscriminantZeroSlot.mdisc_eq_zero_of_eq_zero {D : ℕ} (A : Fin D → Matrix (Fin D) (Fin D) ℂ) (k : Fin D) (hk : A k = 0) :
    mdisc A = 0 := by sorry
