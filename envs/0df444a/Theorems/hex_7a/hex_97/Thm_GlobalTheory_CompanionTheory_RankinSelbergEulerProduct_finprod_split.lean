-- Prove2me | Theorems.hex_7a.hex_97.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_finprod_split
-- name    : GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.finprod_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:05.63117+00:00
-- url     : https://prove2.me/theorems/7a9731b5-a9cb-50af-9f78-ba3d303ef039
-- title:
--   Rankin Selberg Euler Product: finprod split
-- statement:
--   The Rankin Selberg Euler Product construction uses the finprod split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProductPartial.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProductPartial.lean#L17-L27

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ca.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductPartial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergEulerProduct

theorem GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.finprod_split {α M : Type*} [CommMonoid M] (f : α → M) (S : Finset α)
    (hf : (Function.mulSupport f).Finite) :
    ∏ᶠ v, f v = (∏ v : S, f v.1) * ∏ᶠ v : {v // v ∉ S}, f v.1 := by sorry
