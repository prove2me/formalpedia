-- Prove2me | Theorems.hex_61.hex_b7.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_co_LN
-- name    : CompanionTheory.PlacePermOperatorBicommutantSpan.co_LN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:11:26.940592+00:00
-- url     : https://prove2.me/theorems/61b75302-00c4-53de-8c2e-2c92f28fd0ae
-- title:
--   Place Perm Operator Bicommutant Span: co LN
-- statement:
--   The Place Perm Operator Bicommutant Span construction uses the co LN property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ThetaDilations/OrbitAdelic.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ThetaDilations/OrbitAdelic.lean#L35-L43

import Definitions.hex_44.hex_c9.Def_CompanionTheory_AutomorphicTheory_ThetaDilations_SqPosOfNe
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_0f.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScalingStatement
import Definitions.hex_01.hex_40.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureLinearChangeStatement
import Definitions.hex_2e.hex_fe.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilRepresentationQuadraticDatumStatement
import Definitions.hex_ad.hex_eb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_IwasawaDecompositionAdelicSL2Statement
import Definitions.hex_c9.hex_0b.Def_CompanionTheory_AutomorphicTheory_ThetaDilations_OrbitAdelic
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
open CompanionTheory CompanionTheory.PlacePermOperatorBicommutantSpan
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]

theorem CompanionTheory.PlacePermOperatorBicommutantSpan.co_LN {N : ℕ} (hN : 0 < N) : CO (LN F ι N) := by sorry
