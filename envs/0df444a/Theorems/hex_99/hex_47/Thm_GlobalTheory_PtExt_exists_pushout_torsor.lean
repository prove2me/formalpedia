-- Prove2me | Theorems.hex_99.hex_47.Thm_GlobalTheory_PtExt_exists_pushout_torsor
-- name    : GlobalTheory.PtExt.exists_pushout_torsor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:41:36.819753+00:00
-- url     : https://prove2.me/theorems/9947a905-8b89-549c-a0bc-33023d8f7783
-- title:
--   Pt Ext: exists pushout torsor
-- statement:
--   The Pt Ext construction uses the exists pushout torsor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPushoutTorsorNTorsionCharacter.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPushoutTorsorNTorsionCharacter.lean#L23-L32

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsCharZero
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_ea.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushoutTorsorSectionEveryPointStatement
import Definitions.hex_5a.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionDifferenceOneCochainStatement
import Definitions.hex_f1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionAdditionTwoPointFunctionStatement
import Definitions.hex_e5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCocOfIsSecDiff
import Definitions.hex_7d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAddOfIsSecDiffIsSecAdd
import Definitions.hex_82.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChiEqOfTorsion
import Definitions.hex_ac.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushoutTorsorNTorsionCharacter
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
set_option autoImplicit false
open GlobalTheory GlobalTheory.PtExt

theorem GlobalTheory.PtExt.exists_pushout_torsor : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] [IsCommMonObj A] (n : ℕ), (n : R) = 0 → HasRoots A n → ∀ b : Fn0 A, IsTorsChar n b → ∃ (u : Fn1 A) (g : Fn2 A), IsCoc (whole A) u ∧ IsAdd u g ∧ ∀ (D : Type) [CommRing D] [Algebra R D] (x : Pt A D), x ^ n = 1 → chi n g D x = b D x := by sorry
