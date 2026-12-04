-- Prove2me | Theorems.hex_9b.hex_6e.Thm_GlobalTheory_Proof_ConjugateTransposeMajorant_csum_eq_coord
-- name    : GlobalTheory.Proof.ConjugateTransposeMajorant.csum_eq_coord
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:40:02.89702+00:00
-- url     : https://prove2.me/theorems/9b6e86fc-4e5b-54f7-aacd-1062e6d7b6b3
-- title:
--   Conjugate Transpose Majorant: csum eq coord
-- statement:
--   The Conjugate Transpose Majorant construction uses the csum eq coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateTransposeMajorant.lean#L17-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateTransposeMajorant.lean#L17-L44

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

theorem GlobalTheory.Proof.ConjugateTransposeMajorant.csum_eq_coord (S : CSD K) (f g : S.Forms) :
    S.csum (f : S.Cl → S.V) (g : S.Cl → S.V) = star (fun a => S.basis.repr f a) ⬝ᵥ S.H *ᵥ fun a => S.basis.repr g a := by sorry
