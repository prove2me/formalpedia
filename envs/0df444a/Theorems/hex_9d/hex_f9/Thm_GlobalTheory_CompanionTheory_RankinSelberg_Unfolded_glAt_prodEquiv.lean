-- Prove2me | Theorems.hex_9d.hex_f9.Thm_GlobalTheory_CompanionTheory_RankinSelberg_Unfolded_glAt_prodEquiv
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.Unfolded.glAt_prodEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:46.700338+00:00
-- url     : https://prove2.me/theorems/9df96edf-d6d3-54ef-9d9b-a830484ffbe1
-- title:
--   Unfolded: gl At prod Equiv
-- statement:
--   The Unfolded construction uses the gl At prod Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProduct.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProduct.lean#L23-L27

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_b8.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProduct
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.Unfolded
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RankinSelberg.Unfolded.glAt_prodEquiv (v : Pl) (g : G2) :
    glAt v (AdelicGLn.prodEquiv ℚ 2 g).2 = finAt v g := by sorry
