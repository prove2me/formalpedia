-- Prove2me | Theorems.hex_72.hex_77.Thm_GlobalTheory_CompanionTheory_SW_CoefEis_hasSum_integral_cosets
-- name    : GlobalTheory.CompanionTheory.SW.CoefEis.hasSum_integral_cosets
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:28:49.451741+00:00
-- url     : https://prove2.me/theorems/72770b13-1cac-5c32-ab29-5d4270ded339
-- title:
--   Coef Eis: has Sum integral cosets
-- statement:
--   The Coef Eis construction uses the has Sum integral cosets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/SchurFunctionSmoothRightInvariant.lean#L84-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/SchurFunctionSmoothRightInvariant.lean#L84-L111

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_4d.hex_a2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaFunctionGrowthBoundStatement
import Definitions.hex_c9.hex_33.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeFundamentalDomainVolumeStatement
import Definitions.hex_0f.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScalingStatement
import Definitions.hex_1e.hex_7d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchurFunctionSmoothRightInvariant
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.CoefEis

theorem GlobalTheory.CompanionTheory.SW.CoefEis.hasSum_integral_cosets : ∀ (G Q : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [Countable Q] (lf : Measure G) [lf.IsAddLeftInvariant] (s : Q → G) (W : Set G), IsOpen W → (∀ y, ∃ q, y - s q ∈ W) → (∀ q q', (∃ w ∈ W, ∃ w' ∈ W, s q + w = s q' + w') → q = q') → ∀ g : G → ℂ, Integrable g lf → (∀ y, ∀ w ∈ W, g (y + w) = g y) → HasSum (fun q => ((lf W).toReal : ℂ) * g (s q)) (∫ y, g y ∂lf) := by sorry
