-- Prove2me | Theorems.hex_cd.hex_52.Thm_GlobalTheory_DualKer_leftKer_eq_one
-- name    : GlobalTheory.DualKer.leftKer_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:55:00.192696+00:00
-- url     : https://prove2.me/theorems/cd528a9a-23cd-50ff-a462-cb0b0774ce2d
-- title:
--   Dual Ker: left Ker eq one
-- statement:
--   The Dual Ker construction uses the left Ker eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualPoincareLeftKernelTrivialAlgClosed.lean#L31-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualPoincareLeftKernelTrivialAlgClosed.lean#L31-L47

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_e5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientAbelianVarietyFiniteSubgroupSchemeStatement
import Definitions.hex_f7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAmpleKernelFiniteSubgroupSchemeStatement
import Definitions.hex_8e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubgroupSchemePoincareLeftKernelStatement
import Definitions.hex_bb.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKernelOfLineBundleOfDualPairLeftTrivialStatement
import Definitions.hex_f5.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionFiniteSurjectiveAbelianStatement
import Definitions.hex_ed.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareBundleDescendsQuotientFiniteSubgroupStatement
import Definitions.hex_4a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFamilyTrivialOfQuotientPullbackTrivialStatement
import Definitions.hex_b5.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialAdditiveFamilyKilledByIsogenyStatement
import Definitions.hex_b9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPoincareLeftKernelTrivialAlgClosed
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_8b.hex_d4.Thm_GlobalTheory_DualCon_Fam_ev
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DualKer

theorem GlobalTheory.DualKer.leftKer_eq_one : ∀ (K : Type) [Field K] [IsAlgClosed K] (A B : Over (Sp K)) [GrpObj A] [GrpObj B] (g : ℕ) (P : LB (A ⊗ B).left), IsAbelianScheme A → IsAbelianScheme B → SmoothOfRelativeDimension g A.hom → SmoothOfRelativeDimension g B.hom → IsDual A B P → ∀ (T : Over (Sp K)) (x : T ⟶ A), Triv (ev P (fst T B ≫ x) (snd T B)) → x = 1 := by sorry
