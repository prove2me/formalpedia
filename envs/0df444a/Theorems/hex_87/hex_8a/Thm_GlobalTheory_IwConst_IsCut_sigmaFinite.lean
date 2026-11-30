-- Prove2me | Theorems.hex_87.hex_8a.Thm_GlobalTheory_IwConst_IsCut_sigmaFinite
-- name    : GlobalTheory.IwConst.IsCut.sigmaFinite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:24:03.80403+00:00
-- url     : https://prove2.me/theorems/878a4940-e2af-58c6-a30a-2e2b476d6468
-- title:
--   Is Cut: sigma Finite
-- statement:
--   The Is Cut construction uses the sigma Finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalisedIwasawaIntegralSmallBallAsymptotics.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalisedIwasawaIntegralSmallBallAsymptotics.lean#L29-L33

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_cb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureMatrixAlgebraSubgroupLocalAsymptoticStatement
import Definitions.hex_81.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoProdGaugeMeasuresGaugeBodyStatement
import Definitions.hex_37.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusPropertiesStatement
import Definitions.hex_10.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaFactorsNearOneGivenCompactFactorStatement
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaProductGaugeSandwichNearOneStatement
import Definitions.hex_a9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoSmallBallDensityOfSqueezeStatement
import Definitions.hex_54.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedIwasawaIntegralSmallBallAsymptotics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
open GlobalTheory GlobalTheory.IwConst

theorem GlobalTheory.IwConst.IsCut.sigmaFinite {n d : ℕ} {ε : Fin n → Bool} {S : Set (Formalism.REAL.UJ ε)}
    {E : Fin d → Matrix (Fin n) (Fin n) ℂ} (h : IsCut ε S E) {μ : Measure (Formalism.REAL.UJ ε)}
    (hμ : IsGaugeSub S d μ) : SigmaFinite μ := by sorry
