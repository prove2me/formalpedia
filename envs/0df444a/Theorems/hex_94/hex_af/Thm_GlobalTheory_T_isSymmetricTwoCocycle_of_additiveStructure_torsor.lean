-- Prove2me | Theorems.hex_94.hex_af.Thm_GlobalTheory_T_isSymmetricTwoCocycle_of_additiveStructure_torsor
-- name    : GlobalTheory.T.isSymmetricTwoCocycle_of_additiveStructure_torsor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T15:50:07.802214+00:00
-- url     : https://prove2.me/theorems/94af2c6f-a447-5730-802f-ec2b6c0b13cf
-- title:
--   T: is Symmetric Two Cocycle of additive Structure torsor
-- statement:
--   The T construction uses the is Symmetric Two Cocycle of additive Structure torsor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSymmetricTwoCocycleOfAdditiveStructureTorsorStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSymmetricTwoCocycleOfAdditiveStructureTorsorStatement.lean#L10-L11

import Mathlib
import Definitions.hex_c2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricTwoCocycleOfAdditiveStructureTorsor
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_65.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricTwoCocycleOfAdditiveStructureTorsorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isSymmetricTwoCocycle_of_additiveStructure_torsor : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A → ∀ (f : Fn1 A) (g : Fn2 A), IsAdd f g → IsSymCoc g := by sorry
