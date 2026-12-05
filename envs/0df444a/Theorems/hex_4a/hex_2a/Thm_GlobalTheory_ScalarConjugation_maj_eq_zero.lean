-- Prove2me | Theorems.hex_4a.hex_2a.Thm_GlobalTheory_ScalarConjugation_maj_eq_zero
-- name    : GlobalTheory.ScalarConjugation.maj_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:49:43.782512+00:00
-- url     : https://prove2.me/theorems/4a2afbbe-47ca-5ed1-8c29-71ecfa9c98fb
-- title:
--   Scalar Conjugation: maj eq zero
-- statement:
--   The Scalar Conjugation construction uses the maj eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/TwistSurvey/ScalAtZeroOfLiftMat.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/TwistSurvey/ScalAtZeroOfLiftMat.lean#L18-L33

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_ScalAtZeroOfLiftMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.ScalarConjugation
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Links
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem GlobalTheory.ScalarConjugation.maj_eq_zero {n : ℕ} (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) (v : InfinitePlace K) (x y : Fin n → K)
    (h : Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) X v x x = 0) : Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) X v x y = 0 := by sorry
