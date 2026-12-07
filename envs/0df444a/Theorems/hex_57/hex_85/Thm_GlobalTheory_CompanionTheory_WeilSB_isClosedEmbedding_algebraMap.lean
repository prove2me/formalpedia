-- Prove2me | Theorems.hex_57.hex_85.Thm_GlobalTheory_CompanionTheory_WeilSB_isClosedEmbedding_algebraMap
-- name    : GlobalTheory.CompanionTheory.WeilSB.isClosedEmbedding_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:22:46.658997+00:00
-- url     : https://prove2.me/theorems/57858c38-fffb-5ec9-8944-dd3bc70029f2
-- title:
--   Weil SB: is Closed Embedding algebra Map
-- statement:
--   The Weil SB construction uses the is Closed Embedding algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnstatedLocalWeilLemma.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnstatedLocalWeilLemma.lean#L18-L25

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSB
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.WeilSB.isClosedEmbedding_algebraMap (h : Continuous (algebraMap F E)) :
    Topology.IsClosedEmbedding (algebraMap F E) := by sorry
