-- Prove2me | Theorems.hex_4b.hex_87.Thm_GlobalTheory_Unf_Model_trace_inverseGram_conj_smul_eq
-- name    : GlobalTheory.Unf.Model.trace_inverseGram_conj_smul_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T20:56:31.99006+00:00
-- url     : https://prove2.me/theorems/4b87f083-4a03-5e49-8eeb-e6eda43a8c04
-- title:
--   Model: trace inverse Gram conj smul eq
-- statement:
--   The Model construction uses the trace inverse Gram conj smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/TraceInverseGramConjSmulEq.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/TraceInverseGramConjSmulEq.lean#L64-L73

import Mathlib
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_cc.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TraceInverseGramConjSmulEq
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

theorem GlobalTheory.Unf.Model.trace_inverseGram_conj_smul_eq {R : Type} [CommRing R] {a b c : ℕ} (τ : Matrix (Fin a) (Fin b) R) (x : Matrix (Fin b) (Fin c) R)
    (g : Matrix (Fin c) (Fin c) R) (y : Matrix (Fin c) (Fin b) R) (σ : Matrix (Fin b) (Fin a) R)
    (k : Matrix (Fin a) (Fin a) R) (k' : Matrix (Fin b) (Fin b) R) {r s t : R} (e : σ * (k * τ) = t • k')
    (e1 : s * (r * t) = 1) :
    r • s • (τ * (x * (g * (y * (σ * k))))).trace = (g * (y * (k' * x))).trace := by sorry
