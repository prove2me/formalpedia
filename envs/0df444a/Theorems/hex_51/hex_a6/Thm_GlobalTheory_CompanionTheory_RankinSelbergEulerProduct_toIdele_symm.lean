-- Prove2me | Theorems.hex_51.hex_a6.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_toIdele_symm
-- name    : GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.toIdele_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:44.90086+00:00
-- url     : https://prove2.me/theorems/51a68b38-4036-5377-b6d5-5e5fb2a9acb1
-- title:
--   Rankin Selberg Euler Product: to Idele symm
-- statement:
--   The Rankin Selberg Euler Product construction uses the to Idele symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProductPartial.lean#L81-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProductPartial.lean#L81-L89

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ca.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductPartial
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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

theorem GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.toIdele_symm (c : HeckeCharacter ℚ) (a : (InfiniteAdeleRing ℚ)ˣ) (b : Afˣ) :
    (c.toIdele ((IdeleGroup.prodEquiv ℚ).symm (a, b)) : ℂ) =
      (GodementSection.infChar c a : ℂ) * ∏ᶠ v : Pl, ((localChar c v (lf v b) : ℂˣ) : ℂ) := by sorry
