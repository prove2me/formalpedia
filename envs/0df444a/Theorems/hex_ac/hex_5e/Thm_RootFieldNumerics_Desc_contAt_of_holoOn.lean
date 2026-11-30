-- Prove2me | Theorems.hex_ac.hex_5e.Thm_RootFieldNumerics_Desc_contAt_of_holoOn
-- name    : RootFieldNumerics.Desc.contAt_of_holoOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:15:58.599146+00:00
-- url     : https://prove2.me/theorems/ac5e3d75-f861-509e-a860-698ada0dec3f
-- title:
--   Desc: cont At of holo On
-- statement:
--   The Desc construction uses the cont At of holo On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ContAtOfHoloOn.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ContAtOfHoloOn.lean#L17-L26

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_42.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannExtensionOfLogGrowth
import Definitions.hex_74.hex_66.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeSheets
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_df.hex_19.Def_Development_WeilBound_CoreStatements_FlagImmersions_ContAtOfHoloOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open RootFieldNumerics.Desc
variable {e : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem RootFieldNumerics.Desc.contAt_of_holoOn (A : FinHolAtlas e X) {U : Set X} {f : X → ℂ} (hf : A.HoloOn U f) {x : X} (hx : x ∈ U) :
    ContinuousAt f x := by sorry
