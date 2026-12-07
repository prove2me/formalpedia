-- Prove2me | Theorems.hex_50.hex_ae.Thm_GlobalTheory_BcUnique_loc_ddc_fn
-- name    : GlobalTheory.BcUnique.loc_ddc_fn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T19:29:16.454717+00:00
-- url     : https://prove2.me/theorems/50ae2bf4-6083-591f-94a3-27984d701141
-- title:
--   Bc Unique: loc ddc fn
-- statement:
--   The Bc Unique construction uses the loc ddc fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcLaplacianLocalFormulaSphere.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcLaplacianLocalFormulaSphere.lean#L15-L27

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_93.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqOfLocalEq
import Definitions.hex_6f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLaplacianLocalFormulaSphere
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set MeasureTheory Filter
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique GlobalTheory.HermFrame
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff Real Topology
open GlobalTheory GlobalTheory.BcUnique

theorem GlobalTheory.BcUnique.loc_ddc_fn {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n) (g : M → ℝ) (i : A.ι) {x : V n}
    (hx : x ∈ (A.e i).target) {u : V n → ℝ} (hu : ContDiffAt ℝ 2 u x) (h : ∀ v, g ((A.e i).symm v) = u v) :
    A.loc (A.ddc (A.fn g)) i x = ofValues (ddc u x) := by sorry
