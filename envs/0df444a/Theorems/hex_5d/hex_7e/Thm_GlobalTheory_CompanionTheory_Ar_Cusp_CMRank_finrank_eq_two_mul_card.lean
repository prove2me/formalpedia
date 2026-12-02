-- Prove2me | Theorems.hex_5d.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_CMRank_finrank_eq_two_mul_card
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.CMRank.finrank_eq_two_mul_card
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T17:30:17.952305+00:00
-- url     : https://prove2.me/theorems/5d7e5430-91fc-5f65-af69-b9fcabc4c309
-- title:
--   CMRank: finrank eq two mul card
-- statement:
--   The CMRank construction uses the finrank eq two mul card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CMFieldDegreeEqTwiceCard.lean#L59-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CMFieldDegreeEqTwiceCard.lean#L59-L64

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_b7.hex_47.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BlockGLSupportedMemMirabolicSupported
import Definitions.hex_19.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CMFieldDegreeEqTwiceCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.CMRank

theorem GlobalTheory.CompanionTheory.Ar.Cusp.CMRank.finrank_eq_two_mul_card : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Ψ : Type) [Fintype Ψ]
    (σ : Ψ → (𝓞 E →+* ℂ)), IsCMFam σ → Module.finrank ℚ E = 2 * Fintype.card Ψ := by sorry
