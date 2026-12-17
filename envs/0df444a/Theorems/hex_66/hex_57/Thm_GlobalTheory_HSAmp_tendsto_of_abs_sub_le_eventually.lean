-- Prove2me | Theorems.hex_66.hex_57.Thm_GlobalTheory_HSAmp_tendsto_of_abs_sub_le_eventually
-- name    : GlobalTheory.HSAmp.tendsto_of_abs_sub_le_eventually
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:06:43.517741+00:00
-- url     : https://prove2.me/theorems/6657401a-8254-5101-9753-683e3162ee1c
-- title:
--   HSAmp: tendsto of abs sub le eventually
-- statement:
--   The HSAmp construction uses the tendsto of abs sub le eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoBergmanMeasureChernFormPow.lean#L16-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoBergmanMeasureChernFormPow.lean#L16-L43

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_e3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BergmanFunctionTotalMassExtremalStatement
import Definitions.hex_60.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsFinsumIntegralWeightSubLe
import Definitions.hex_44.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVolumeDensityFiniteIsOpenPosStatement
import Definitions.hex_f6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramPosDefL2LeSupOfLinIndepStatement
import Definitions.hex_69.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicMorseSectionsMLAddAUniformStatement
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChernTopPowerVolumeDensityRatioStatement
import Definitions.hex_77.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoBergmanMeasureChernFormPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
open GlobalTheory GlobalTheory.HSAmp

theorem GlobalTheory.HSAmp.tendsto_of_abs_sub_le_eventually (a q : ℕ → ℝ) (I G W V C : ℝ) (hC : 0 ≤ C) (hq : Tendsto q atTop (𝓝 G))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, |a m - I - ε * W| ≤ C * (G + ε * V - q m)) : Tendsto a atTop (𝓝 I) := by sorry
