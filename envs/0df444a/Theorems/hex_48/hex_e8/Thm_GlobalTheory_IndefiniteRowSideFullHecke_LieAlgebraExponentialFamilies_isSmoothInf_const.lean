-- Prove2me | Theorems.hex_48.hex_e8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LieAlgebraExponentialFamilies_isSmoothInf_const
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.isSmoothInf_const
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:06:45.735131+00:00
-- url     : https://prove2.me/theorems/48e8d144-0366-5b0e-bab2-c96ef5c9c1cd
-- title:
--   Lie Algebra Exponential Families: is Smooth Inf const
-- statement:
--   The Lie Algebra Exponential Families construction uses the is Smooth Inf const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/WordDerivatives.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/WordDerivatives.lean#L58-L59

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.isSmoothInf_const (V : HSp D) (e : LieInf V → GA D V) (c : ℂ) : IsSmoothInf V e fun _ => c := by sorry
