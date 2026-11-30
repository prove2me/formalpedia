-- Prove2me | Theorems.hex_92.hex_d5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LieAlgebraExponentialFamilies_wordDer_const
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.wordDer_const
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:14:21.053234+00:00
-- url     : https://prove2.me/theorems/92d593fc-b1b1-466d-b470-b84001d0ccd3
-- title:
--   Lie Algebra Exponential Families: word Der const
-- statement:
--   The Lie Algebra Exponential Families construction uses the word Der const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/WordDerivatives.lean#L134-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/WordDerivatives.lean#L134-L142

import Mathlib
import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_34.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WordDerivatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.wordDer_const (V : HSp D) (e : LieInf V → GA D V) (l : List (LieInf V)) (c : ℂ) :
    ∃ c' : ℂ, wordDer V e l (fun _ => c) = fun _ => c' := by sorry
