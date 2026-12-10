-- Prove2me | Theorems.hex_da.hex_76.Thm_GlobalTheory_CompanionTheory_RSPlane_cc_ne_zero
-- name    : GlobalTheory.CompanionTheory.RSPlane.cc_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T13:57:28.633076+00:00
-- url     : https://prove2.me/theorems/da763c38-4652-5283-b8b7-5c0382aaa6a4
-- title:
--   RSPlane: cc ne zero
-- statement:
--   The RSPlane construction uses the cc ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFifthOfSecond.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFifthOfSecond.lean#L61-L64

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompSymm
import Definitions.hex_5d.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecond
import Theorems.hex_99.hex_5b.Thm_GlobalTheory_Published_cc_ne_zero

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
omit [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RSPlane.cc_ne_zero : cc F ≠ 0 := by sorry
