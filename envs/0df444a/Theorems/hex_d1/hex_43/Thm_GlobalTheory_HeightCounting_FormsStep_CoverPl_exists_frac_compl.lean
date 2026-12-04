-- Prove2me | Theorems.hex_d1.hex_43.Thm_GlobalTheory_HeightCounting_FormsStep_CoverPl_exists_frac_compl
-- name    : GlobalTheory.HeightCounting.FormsStep.CoverPl.exists_frac_compl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:53:43.286731+00:00
-- url     : https://prove2.me/theorems/d1434430-b163-5023-9461-80f216e007b3
-- title:
--   Cover Pl: exists frac compl
-- statement:
--   The Cover Pl construction uses the exists frac compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTwistIndexOfCoefficientFieldPlace.lean#L68-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTwistIndexOfCoefficientFieldPlace.lean#L68-L90

import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_7d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistIndexOfCoefficientFieldPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX
  GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep GlobalTheory.HeightCounting.FormsStep.CoverPl
variable {K : Type} [Field K]

theorem GlobalTheory.HeightCounting.FormsStep.CoverPl.exists_frac_compl {A : Type} [CommRing A] [IsDomain A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]
    (q : Ideal A) [q.IsPrime] (hq : q ≠ ⊥) (z : K) :
    ∃ a s : A, s ∉ q ∧ (z * algebraMap A K s = algebraMap A K a ∨ z * algebraMap A K a = algebraMap A K s) := by sorry
