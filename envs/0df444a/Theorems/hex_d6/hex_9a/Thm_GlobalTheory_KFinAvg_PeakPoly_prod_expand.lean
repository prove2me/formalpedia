-- Prove2me | Theorems.hex_d6.hex_9a.Thm_GlobalTheory_KFinAvg_PeakPoly_prod_expand
-- name    : GlobalTheory.KFinAvg.PeakPoly.prod_expand
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:44:20.169229+00:00
-- url     : https://prove2.me/theorems/d69a9435-5221-5aa3-9a3e-1bc9c67bae51
-- title:
--   Peak Poly: prod expand
-- statement:
--   The Peak Poly construction uses the prod expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryRealTraceBumpPowFiniteTranslationStablePo.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryRealTraceBumpPowFiniteTranslationStablePo.lean#L19-L24

import Definitions.hex_93.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactKH
import Definitions.hex_0c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRealTraceBumpPowFiniteTranslationStablePo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.KFinAvg GlobalTheory.KFinAvg.PeakPoly

theorem GlobalTheory.KFinAvg.PeakPoly.prod_expand {ι D X : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]
    (x : D → X → ℂ) (c : ι → D → ℂ) (g : X) :
    ∏ j, ∑ e, c j e * x e g = ∑ t : ι → D, (∏ j, c j (t j)) * ∏ j, x (t j) g := by sorry
