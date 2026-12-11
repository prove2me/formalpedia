-- Prove2me | Theorems.hex_8b.hex_5b.Thm_GlobalTheory_CompanionTheory_RSPlane_measurable_push
-- name    : GlobalTheory.CompanionTheory.RSPlane.measurable_push
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T13:56:02.361514+00:00
-- url     : https://prove2.me/theorems/8b5bff15-b3c0-569a-a824-6e6aa93e8251
-- title:
--   RSPlane: measurable push
-- statement:
--   The RSPlane construction uses the measurable push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFifthOfSecond.lean#L414-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFifthOfSecond.lean#L414-L416

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompSymm
import Definitions.hex_5d.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open ValuativeRel
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]

theorem GlobalTheory.CompanionTheory.RSPlane.measurable_push : Measurable fun p : integralGL F 2 × Fˣ =>
    (![0, (p.2 : F)] ᵥ* (p.1.1 : Matrix (Fin 2) (Fin 2) F) : Fin 2 → F) := by sorry
