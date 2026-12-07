-- Prove2me | Theorems.hex_4b.hex_33.Thm_GlobalTheory_CompanionTheory_WS_PF_isSB_pF
-- name    : GlobalTheory.CompanionTheory.WS.PF.isSB_pF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:17.440478+00:00
-- url     : https://prove2.me/theorems/4b33e379-d683-5833-9a28-960bff65a7ac
-- title:
--   PF: is SB p F
-- statement:
--   The PF construction uses the is SB p F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierSchwartzBruhatPlane.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierSchwartzBruhatPlane.lean#L14-L22

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_f1.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactWhittakerEqGodementLocal
import Definitions.hex_7b.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierSchwartzBruhatPlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS GlobalTheory.CompanionTheory.WS.PF

theorem GlobalTheory.CompanionTheory.WS.PF.isSB_pF : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (χ : AddChar F Circle), IsStd χ → ∀ Φ : F × F → ℂ, GlobalTheory.CompanionTheory.WS.IsSB Φ → GlobalTheory.CompanionTheory.WS.IsSB (GlobalTheory.CompanionTheory.WS.pF χ Φ) := by sorry
