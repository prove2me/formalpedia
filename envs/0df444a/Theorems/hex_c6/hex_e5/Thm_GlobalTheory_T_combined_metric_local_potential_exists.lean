-- Prove2me | Theorems.hex_c6.hex_e5.Thm_GlobalTheory_T_combined_metric_local_potential_exists
-- name    : GlobalTheory.T.combined_metric_local_potential_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:50:31.924578+00:00
-- url     : https://prove2.me/theorems/c6e52879-6266-5b22-9cb6-3fae46db8b1b
-- title:
--   T: combined metric local potential exists
-- statement:
--   The T construction uses the combined metric local potential exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CombinedMetricLocalPotentialExistsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CombinedMetricLocalPotentialExistsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_2e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinedMetricLocalPotentialExists
import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_2e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinedMetricLocalPotentialExistsStatement
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_DivisibleUnits_target
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.combined_metric_local_potential_exists : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (e : ℕ) (M : Man e) (I : ManIs M Y) (ι : Type) [Fintype ι] (Mb : Adl (cxSt F) Y) (ρ : ι → Adl (cxSt F) Y) (t : ι → ℝ) (g : ∀ σ, Pts Y σ → ℝ) (a : Fin (M.n + 1)) (Q : ι → LocPot (M.X a)), IsComb Mb ρ t g → (∀ i, IsPot (I.pt a) ((ρ i).m (I.ε a)) (Q i) ∧ IsPotential (M.A a) (Q i)) → (M.A a).Smooth (fun z => g (I.ε a) (I.pt a z)) → ∃ QM : LocPot (M.X a), IsPot (I.pt a) (Mb.m (I.ε a)) QM ∧ IsPotential (M.A a) QM ∧ ∀ j, ∀ y ∈ ((M.A a).chart j).target, ∀ w, leviAt (M.A a) QM j y w = ((Mb.n : ℕ) : ℝ) * (∑ i, t i / (((ρ i).n : ℕ) : ℝ) * leviAt (M.A a) (Q i) j y w + leviAt (M.A a) (LocPot.ofFun fun z => g (I.ε a) (I.pt a z)) j y w) := by sorry
