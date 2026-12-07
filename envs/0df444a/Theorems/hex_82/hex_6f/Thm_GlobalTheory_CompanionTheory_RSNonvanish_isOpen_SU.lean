-- Prove2me | Theorems.hex_82.hex_6f.Thm_GlobalTheory_CompanionTheory_RSNonvanish_isOpen_SU
-- name    : GlobalTheory.CompanionTheory.RSNonvanish.isOpen_SU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:18.955043+00:00
-- url     : https://prove2.me/theorems/826fb7e4-7da6-5df8-82ba-604e8500cbec
-- title:
--   RSNonvanish: is Open SU
-- statement:
--   The RSNonvanish construction uses the is Open SU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalNonvanishing.lean#L216-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalNonvanishing.lean#L216-L217

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a7.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSNonvanish
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RSNonvanish.isOpen_SU (L : ℤ) : IsOpen (SU L : Set Fˣ) := by sorry
