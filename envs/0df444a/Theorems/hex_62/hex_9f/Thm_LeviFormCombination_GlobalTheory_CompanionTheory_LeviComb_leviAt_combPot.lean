-- Prove2me | Theorems.hex_62.hex_9f.Thm_LeviFormCombination_GlobalTheory_CompanionTheory_LeviComb_leviAt_combPot
-- name    : LeviFormCombination.GlobalTheory.CompanionTheory.LeviComb.leviAt_combPot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:03:51.655587+00:00
-- url     : https://prove2.me/theorems/629fa7b7-7e39-54c1-81de-cdcbf4e22e22
-- title:
--   Levi Comb: levi At comb Pot
-- statement:
--   The Levi Comb construction uses the levi At comb Pot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviAtLinearCombinationPotential.lean#L34-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviAtLinearCombinationPotential.lean#L34-L45

import Mathlib
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PnPosOfGeneratesAt
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_f8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtLinearCombinationPotential
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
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
open LeviFormCombination
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CxPts GlobalTheory.Mean4O.CombForm
noncomputable section
open LeviFormCombination.GlobalTheory LeviFormCombination.GlobalTheory.CompanionTheory LeviFormCombination.GlobalTheory.CompanionTheory.LeviComb

theorem LeviFormCombination.GlobalTheory.CompanionTheory.LeviComb.leviAt_combPot (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X) (ι : Type) [Fintype ι]
    (P : ι → LocPot X) (a : ι → ℝ) (u : X → ℝ) (hP : ∀ i, IsPotential A (P i)) (hu : A.Smooth u) :
    ∀ j, ∀ y ∈ (A.chart j).target, ∀ w,
      leviAt A (InhabCalc.combPot P a u) j y w = ∑ i, a i * leviAt A (P i) j y w + leviAt A (LocPot.ofFun u) j y w := by sorry
