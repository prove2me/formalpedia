-- Prove2me | Theorems.hex_61.hex_c2.Thm_GlobalTheory_T_mem_kernelOfLineBundle_of_dualPair_left_trivial
-- name    : GlobalTheory.T.mem_kernelOfLineBundle_of_dualPair_left_trivial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:14:05.49004+00:00
-- url     : https://prove2.me/theorems/61c2b186-0d7c-5d3d-b2ce-ac68906a4334
-- title:
--   T: mem kernel Of Line Bundle of dual Pair left trivial
-- statement:
--   The T construction uses the mem kernel Of Line Bundle of dual Pair left trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemKernelOfLineBundleOfDualPairLeftTrivialStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemKernelOfLineBundleOfDualPairLeftTrivialStatement.lean#L11-L12

import Mathlib
import Definitions.hex_11.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKernelOfLineBundleOfDualPairLeftTrivial
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_bb.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKernelOfLineBundleOfDualPairLeftTrivialStatement
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_kernelOfLineBundle_of_dualPair_left_trivial : ∀ (K : Type) [Field K] [IsAlgClosed K] (A B : Over (Sp K)) [GrpObj A] [GrpObj B] (P : LB (A ⊗ B).left) (L : LB A.left), IsAbelianScheme A → IsAbelianScheme B → IsDual A B P → L.IsLB → ∀ (T : Over (Sp K)) (x : T ⟶ A), Triv (ev P (fst T B ≫ x) (snd T B)) → GlobalTheory.MemKL A L x := by sorry
