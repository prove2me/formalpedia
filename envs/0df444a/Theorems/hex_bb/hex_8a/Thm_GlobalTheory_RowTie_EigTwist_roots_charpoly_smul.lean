-- Prove2me | Theorems.hex_bb.hex_8a.Thm_GlobalTheory_RowTie_EigTwist_roots_charpoly_smul
-- name    : GlobalTheory.RowTie.EigTwist.roots_charpoly_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:14:44.841708+00:00
-- url     : https://prove2.me/theorems/bb8a328b-3550-5482-8ac0-40e61f63a914
-- title:
--   Eig Twist: roots charpoly smul
-- statement:
--   The Eig Twist construction uses the roots charpoly smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RootsCharpolySmulMatrix.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RootsCharpolySmulMatrix.lean#L38-L41

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne
open scoped TensorProduct
open GlobalTheory GlobalTheory.RowTie GlobalTheory.RowTie.EigTwist

theorem GlobalTheory.RowTie.EigTwist.roots_charpoly_smul {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (u : ℂ) : (u • f).charpoly.roots = f.charpoly.roots.map (· * u) := by sorry
