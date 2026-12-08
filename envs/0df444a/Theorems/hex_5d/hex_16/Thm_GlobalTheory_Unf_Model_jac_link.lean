-- Prove2me | Theorems.hex_5d.hex_16.Thm_GlobalTheory_Unf_Model_jac_link
-- name    : GlobalTheory.Unf.Model.jac_link
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T20:57:04.529724+00:00
-- url     : https://prove2.me/theorems/5d16c41a-5e3d-5c71-bde5-9913706919f8
-- title:
--   Model: jac link
-- statement:
--   The Model construction uses the jac link property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/TraceInverseGramConjSmulEq.lean#L119-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/TraceInverseGramConjSmulEq.lean#L119-L123

import Mathlib
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_cc.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TraceInverseGramConjSmulEq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.Model
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule
variable {ρ : ℕ} {B : BesLev D ρ} {L' : HSp D} {ζ' : Fin L'.rank → D.host.E} (l : Link B L' ζ')

theorem GlobalTheory.Unf.Model.jac_link {ψ : AddChar (AF D.host.F) ℂ} (hψ : ∀ a, ψ (-a) = star (ψ a)) (h : IsLineVec L' ζ') {W W₀ : HSp D} {σ : ℕ}
    (d : HypDec W W₀ σ) (n : GA D W) (f : WO B.L W₀ → ℂ) :
    star (jacS ψ d L' (zEll L' σ ζ') n (fun w => star (f (l.κ W₀ w))) 0) = jacT ψ d B.L (yZero B.L σ B.ζ) n f 0 := by sorry
