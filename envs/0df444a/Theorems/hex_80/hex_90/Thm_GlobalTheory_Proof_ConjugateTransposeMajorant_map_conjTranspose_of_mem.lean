-- Prove2me | Theorems.hex_80.hex_90.Thm_GlobalTheory_Proof_ConjugateTransposeMajorant_map_conjTranspose_of_mem
-- name    : GlobalTheory.Proof.ConjugateTransposeMajorant.map_conjTranspose_of_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:39:55.692664+00:00
-- url     : https://prove2.me/theorems/80905929-9515-50c2-a93d-d9754fd3bfc5
-- title:
--   Conjugate Transpose Majorant: map conj Transpose of mem
-- statement:
--   The Conjugate Transpose Majorant construction uses the map conj Transpose of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateTransposeMajorant.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateTransposeMajorant.lean#L47-L50

import Mathlib
import Definitions.hex_58.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePartBase
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTransposeMajorant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace Matrix
open GlobalTheory.LiftLower
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ConjugateTransposeMajorant
variable {K : Type} [Field K] [NumberField K] [StarRing K]
omit [NumberField K]

theorem GlobalTheory.Proof.ConjugateTransposeMajorant.map_conjTranspose_of_mem {m n : Type} (E : Matrix m n K) (hE : ∀ a k, E a k ∈ cmMax K) (σ : K →+* ℂ) :
    Eᴴ.map σ = (E.map σ)ᴴ := by sorry
