-- Prove2me | Theorems.hex_97.hex_84.Thm_GlobalTheory_JR_LinDesc_sigmaFinite_comap_of_measurable
-- name    : GlobalTheory.JR.LinDesc.sigmaFinite_comap_of_measurable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:10:34.565721+00:00
-- url     : https://prove2.me/theorems/97841e25-ec84-58c7-8f46-48818cd9d7ad
-- title:
--   Lin Desc: sigma Finite comap of measurable
-- statement:
--   The Lin Desc construction uses the sigma Finite comap of measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FubiniCutoffIntegralGeneralLinearTorus.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FubiniCutoffIntegralGeneralLinearTorus.lean#L8-L15

import Mathlib
import Definitions.hex_8b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeftMulTau
import Definitions.hex_7d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleUnitsHaarMeasureDivAbsIsHaarMeasure
import Definitions.hex_e3.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FubiniCutoffIntegralGeneralLinearTorus
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.LinDesc

theorem GlobalTheory.JR.LinDesc.sigmaFinite_comap_of_measurable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (f : X → Y)
    (hf : Measurable f) (μ : Measure Y) [SigmaFinite μ] : SigmaFinite (μ.comap f) := by sorry
