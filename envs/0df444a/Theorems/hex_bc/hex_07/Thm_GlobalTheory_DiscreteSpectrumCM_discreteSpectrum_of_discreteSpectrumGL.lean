-- Prove2me | Theorems.hex_bc.hex_07.Thm_GlobalTheory_DiscreteSpectrumCM_discreteSpectrum_of_discreteSpectrumGL
-- name    : GlobalTheory.DiscreteSpectrumCM.discreteSpectrum_of_discreteSpectrumGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:44:27.784945+00:00
-- url     : https://prove2.me/theorems/bc071f3e-4f70-58c3-9dac-84026158eda6
-- title:
--   Discrete Spectrum CM: discrete Spectrum of discrete Spectrum GL
-- statement:
--   The Discrete Spectrum CM construction uses the discrete Spectrum of discrete Spectrum GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitarisableOfIsSpehOne.lean#L108-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitarisableOfIsSpehOne.lean#L108-L126

import Mathlib
import Definitions.hex_c9.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUnitarisableTrivChar
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_f7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLLocalComponentIsUnitarisStatement
import Definitions.hex_57.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitarisableOfIsSpehOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DefiniteBC GlobalTheory.BcSpeh
open GlobalTheory GlobalTheory.DiscreteSpectrumCM
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem GlobalTheory.DiscreteSpectrumCM.discreteSpectrum_of_discreteSpectrumGL : GlobalTheory.Published.DiscreteSpectrumGL →
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], DiscreteSpectrum E := by sorry
