-- Prove2me | Theorems.hex_90.hex_c9.Thm_GlobalTheory_ChernWeilLine_sameForm_combPot_of_levi
-- name    : GlobalTheory.ChernWeilLine.sameForm_combPot_of_levi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:43:43.784474+00:00
-- url     : https://prove2.me/theorems/90c9faa7-0590-5ac0-ad1e-ffc48b537688
-- title:
--   Chern Weil Line: same Form comb Pot of levi
-- statement:
--   The Chern Weil Line construction uses the same Form comb Pot of levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SameFormOfLeviCombination.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SameFormOfLeviCombination.lean#L11-L25

import Mathlib
import Definitions.hex_fe.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedOfDivisors
import Definitions.hex_f8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtLinearCombinationPotential
import Definitions.hex_26.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianEqOfLeviFormEqStatement
import Definitions.hex_08.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameFormOfLeviCombination
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_DivisibleUnits_target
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
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ChernWeilLine
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Classical
open GlobalTheory GlobalTheory.ChernWeilLine

theorem GlobalTheory.ChernWeilLine.sameForm_combPot_of_levi : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {ι : Type} [Fintype ι]
    (P : LocPot X) (Q : ι → LocPot X) (t : ι → ℝ), (∀ i, IsPotential A (Q i)) →
    (∀ j, ∀ y ∈ (A.chart j).target, ∀ w, leviAt A P j y w = ∑ i, t i * leviAt A (Q i) j y w) →
    GlobalTheory.SameForm A P (InhabCalc.combPot Q t 0) := by sorry
