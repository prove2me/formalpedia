-- Prove2me | Theorems.hex_99.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_AdaptedLen_embOf_conj
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Dict.AdaptedLen.embOf_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T17:30:26.512914+00:00
-- url     : https://prove2.me/theorems/9950498b-ff60-5fec-95e7-fbf65f263281
-- title:
--   Adapted Len: emb Of conj
-- statement:
--   The Adapted Len construction uses the emb Of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NormSqEqAdaptedFrameSum.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NormSqEqAdaptedFrameSum.lean#L58-L61

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_76.hex_25.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormSqEqAdaptedFrameSum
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.Dict.AdaptedLen
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Dict.AdaptedLen.embOf_conj (s : 𝓞 E →+* ℂ) (x : E) :
    embOf s (conjHom (maximalRealSubfield E) E x) = starRingEnd ℂ (embOf s x) := by sorry
