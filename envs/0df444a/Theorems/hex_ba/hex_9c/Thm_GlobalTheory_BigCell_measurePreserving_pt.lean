-- Prove2me | Theorems.hex_ba.hex_9c.Thm_GlobalTheory_BigCell_measurePreserving_pt
-- name    : GlobalTheory.BigCell.measurePreserving_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:24:47.97983+00:00
-- url     : https://prove2.me/theorems/ba9c43d6-d718-5b66-a459-71300f420dea
-- title:
--   Big Cell: measure Preserving pt
-- statement:
--   The Big Cell construction uses the measure Preserving pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIntegrationDensities.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIntegrationDensities.lean#L14-L26

import Definitions.hex_37.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLApply
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_a7.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDensityPushforwardIntegral
import Definitions.hex_68.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIntegrationDensities
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_ed.hex_8c.Thm_GlobalTheory_MixDens_measurePreserving_pt
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
open GlobalTheory GlobalTheory.BigCell

theorem GlobalTheory.BigCell.measurePreserving_pt {ι : Type} [Fintype ι] {r : ι → ℕ} {n D : ℕ}
    (ε : Fin D ≃ Fin n ⊕ (Σ a, Low (r a))) :
    MeasurePreserving (fun x : V n × (∀ a, Low (r a) → ℂ) => BigCell.pt ε x.1 x.2) volume volume := by sorry
