-- Prove2me | Theorems.hex_61.hex_50.Thm_GlobalTheory_CompanionTheory_SW_CoefTheta_tsum_lint
-- name    : GlobalTheory.CompanionTheory.SW.CoefTheta.tsum_lint
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:18:34.14614+00:00
-- url     : https://prove2.me/theorems/61504087-9dbd-5e09-bc00-fc115c001509
-- title:
--   Coef Theta: tsum lint
-- statement:
--   The Coef Theta construction uses the tsum lint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RealQuadraticFormLemma.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RealQuadraticFormLemma.lean#L17-L19

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_c9.hex_33.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeFundamentalDomainVolumeStatement
import Definitions.hex_a1.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaAverageExpectedCountStatement
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_71.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RealQuadraticFormLemma
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.CoefTheta
variable {Ω Z V : Type} [MeasurableSpace Ω] [Countable Z]

theorem GlobalTheory.CompanionTheory.SW.CoefTheta.tsum_lint {Pr : Measure Ω} {s : Z → Ω → ℂ} (hm : ∀ z, Measurable (s z)) :
    ∫⁻ ω, ∑' z, ‖s z ω‖ₑ ∂Pr = ∑' z, ∫⁻ ω, ‖s z ω‖ₑ ∂Pr := by sorry
