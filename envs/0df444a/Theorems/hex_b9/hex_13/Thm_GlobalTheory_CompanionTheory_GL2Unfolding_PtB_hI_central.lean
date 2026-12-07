-- Prove2me | Theorems.hex_b9.hex_13.Thm_GlobalTheory_CompanionTheory_GL2Unfolding_PtB_hI_central
-- name    : GlobalTheory.CompanionTheory.GL2Unfolding.PtB.hI_central
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:16:06.994046+00:00
-- url     : https://prove2.me/theorems/b9133998-5dcf-5ca9-b84c-8dc31de8f189
-- title:
--   Pt B: h I central
-- statement:
--   The Pt B construction uses the h I central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OuterZetaIntegrandBound.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OuterZetaIntegrandBound.lean#L33-L34

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_1e.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTemperedBoundDetOne
import Definitions.hex_5f.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegrandEqIteratedIntegral
import Definitions.hex_91.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OuterZetaIntegrandBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GL2Unfolding.PtB
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2Unfolding.PtB.hI_central (p : Fˣ × Fˣ × GL (Fin 2) F) : hI p = dg2 p.2.1 p.2.1 * (dg2 p.1 1 * p.2.2) := by sorry
