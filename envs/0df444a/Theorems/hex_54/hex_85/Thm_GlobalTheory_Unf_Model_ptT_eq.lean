-- Prove2me | Theorems.hex_54.hex_85.Thm_GlobalTheory_Unf_Model_ptT_eq
-- name    : GlobalTheory.Unf.Model.ptT_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T20:56:10.369805+00:00
-- url     : https://prove2.me/theorems/548599af-140b-5c80-9157-735ab2205b94
-- title:
--   Model: pt T eq
-- statement:
--   The Model construction uses the pt T eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/TraceInverseGramConjSmulEq.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/TraceInverseGramConjSmulEq.lean#L39-L41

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

theorem GlobalTheory.Unf.Model.ptT_eq {W W₀ : HSp D} {σ : ℕ} (d : HypDec W W₀ σ) (n : GA D W) :
    ptT d B.L (yZero B.L σ B.ζ) n = l.κ W₀ (ptS d L' (zEll L' σ ζ') n) := by sorry
