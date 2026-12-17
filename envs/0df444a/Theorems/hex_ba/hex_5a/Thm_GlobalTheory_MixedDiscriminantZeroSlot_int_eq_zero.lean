-- Prove2me | Theorems.hex_ba.hex_5a.Thm_GlobalTheory_MixedDiscriminantZeroSlot_int_eq_zero
-- name    : GlobalTheory.MixedDiscriminantZeroSlot.int_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:01:32.313375+00:00
-- url     : https://prove2.me/theorems/ba5a401f-19c5-5460-9533-a3a355b56f10
-- title:
--   Mixed Discriminant Zero Slot: int eq zero
-- statement:
--   The Mixed Discriminant Zero Slot construction uses the int eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MdiscEqZeroOfEqZero.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MdiscEqZeroOfEqZero.lean#L51-L55

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_86.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MdiscEqZeroOfEqZero
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int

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

theorem GlobalTheory.MixedDiscriminantZeroSlot.int_eq_zero {e : ℕ} (M : Man e) (P : Fin e → M.Pot) (u : M.Fun) (hP : ∀ i σ, IsPotential (M.A σ) (P i σ))
    (i₀ : Fin e) (h₀ : ∀ σ, LeviEq (M.A σ) (P i₀ σ) (LocPot.ofFun fun _ => 0)) : M.int P u = 0 := by sorry
