-- Prove2me | Theorems.hex_91.hex_30.Thm_GlobalTheory_Chain_FockTDec_pderiv_mul_mem
-- name    : GlobalTheory.Chain.FockTDec.pderiv_mul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:19:31.445728+00:00
-- url     : https://prove2.me/theorems/913084c1-982e-5622-af32-d81ec7267557
-- title:
--   Fock TDec: pderiv mul mem
-- statement:
--   The Fock TDec construction uses the pderiv mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockTargetGlActionEqQuadraticAddNonRaising.lean#L66-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockTargetGlActionEqQuadraticAddNonRaising.lean#L66-L77

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_4a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockTargetGlActionEqQuadraticAddNonRaising
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.FockTDec
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
variable {σ : Type}

theorem GlobalTheory.Chain.FockTDec.pderiv_mul_mem (x y : σ) :
    (pderiv y).toLinearMap * LinearMap.mulLeft ℂ (X x : MvPolynomial σ ℂ) ∈ nonRaising σ := by sorry
