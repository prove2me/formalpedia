-- Prove2me | Theorems.hex_bc.hex_4a.Thm_GlobalTheory_MixedDiscriminantZeroSlot_num_cons_eq_zero
-- name    : GlobalTheory.MixedDiscriminantZeroSlot.num_cons_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:54:12.846461+00:00
-- url     : https://prove2.me/theorems/bc4a17b0-f702-5333-9c1d-506725b2e41b
-- title:
--   Mixed Discriminant Zero Slot: num cons eq zero
-- statement:
--   The Mixed Discriminant Zero Slot construction uses the num cons eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MdiscEqZeroOfEqZero.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MdiscEqZeroOfEqZero.lean#L57-L65

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_86.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MdiscEqZeroOfEqZero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d5.hex_4a.Thm_GlobalTheory_FormalLog_CZ_cons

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

theorem GlobalTheory.MixedDiscriminantZeroSlot.num_cons_eq_zero {e : ℕ} {M : Man e} (K : Calc M) (x : K.V) (f : M.Fun) (hf : M.Smooth f)
    (hx : ∀ σ, LeviEq (M.A σ) (K.c1 x σ) (LocPot.ofFun fun _ => 0)) (u : Fin e → K.V) (i : Fin e)
    (hi : u i = K.ar f) : K.num (Fin.cons x u) = 0 := by sorry
