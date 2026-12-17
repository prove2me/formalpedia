-- Prove2me | Theorems.hex_b1.hex_c4.Thm_LeviFormCombination_GlobalTheory_CompanionTheory_LeviComb_levi_sum_add
-- name    : LeviFormCombination.GlobalTheory.CompanionTheory.LeviComb.levi_sum_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:16:46.768176+00:00
-- url     : https://prove2.me/theorems/b1c4cda3-b4c6-5907-a4a7-9515f44bf026
-- title:
--   Levi Comb: levi sum add
-- statement:
--   The Levi Comb construction uses the levi sum add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviAtLinearCombinationPotential.lean#L15-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviAtLinearCombinationPotential.lean#L15-L32

import Mathlib
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PnPosOfGeneratesAt
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_f8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtLinearCombinationPotential
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi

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

theorem LeviFormCombination.GlobalTheory.CompanionTheory.LeviComb.levi_sum_add {e : ℕ} {ι : Type} (s : Finset ι) (a : ι → ℝ) (f : ι → (Fin e → ℂ) → ℝ)
    (g : (Fin e → ℂ) → ℝ) {y : Fin e → ℂ} (hf : ∀ i, ContDiffAt ℝ 2 (f i) y) (hg : ContDiffAt ℝ 2 g y)
    (w : Fin e → ℂ) :
    ContDiffAt ℝ 2 (fun z => ∑ i ∈ s, a i * f i z + g z) y ∧
      levi (fun z => ∑ i ∈ s, a i * f i z + g z) y w = ∑ i ∈ s, a i * levi (f i) y w + levi g y w := by sorry
