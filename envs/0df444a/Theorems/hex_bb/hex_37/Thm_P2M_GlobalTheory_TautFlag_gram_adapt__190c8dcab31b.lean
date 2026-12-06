-- Prove2me | Theorems.hex_bb.hex_37.Thm_P2M_GlobalTheory_TautFlag_gram_adapt__190c8dcab31b
-- name    : P2M_GlobalTheory_TautFlag_gram_adapt__190c8dcab31b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:05:32.434578+00:00
-- url     : https://prove2.me/theorems/bb3760bb-34c8-5783-aaae-b22b90e8e80e
-- title:
--   P2 M Global Theory Taut Flag gram adapt  190c8dcab31b: P2 M Global Theory Taut Flag gram adapt  190c8dcab31b
-- statement:
--   The P2 M Global Theory Taut Flag gram adapt  190c8dcab31b construction uses the P2 M Global Theory Taut Flag gram adapt  190c8dcab31b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TautologicalInnerProductLift.lean#L323-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TautologicalInnerProductLift.lean#L323-L337

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Theorems.hex_29.hex_92.Thm_GlobalTheory_AbLaw_SecBC_sec_ext
import Theorems.hex_2d.hex_ce.Thm_GlobalTheory_AbLaw_Seesaw_sec_ext
import Theorems.hex_fd.hex_d7.Thm_GlobalTheory_AmpleLocal_sec_ext
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self toMod coord ofSec mkSec sec_ext)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.VB GlobalTheory.ProjSpace GlobalTheory.QCoh
open GlobalTheory.CxPts GlobalTheory.HermFrame
open scoped ZeroObject ComplexOrder
open GlobalTheory GlobalTheory.TautFlag
variable {σ : ℤ →+* ℂ}

theorem P2M_GlobalTheory_TautFlag_gram_adapt__190c8dcab31b (j : Fin 2) {y : CxPts (PSpace.str ℤ 1) σ} (hy : y ∈ ptsIn (PSpace.str ℤ 1) σ (chart ℤ 1 j)) :
    ((stdH.h.stepMet flag 1).met σ).gram (adapt₁ j).frame y =
      Matrix.fromBlocks (Matrix.of fun _ _ => nsqV j y) (Matrix.of fun _ _ => ipVT j y)
        (Matrix.of fun _ _ => starRingEnd ℂ (ipVT j y)) 1 := by sorry

alias «GlobalTheory».«TautFlag».«gram_adapt₁» := P2M_GlobalTheory_TautFlag_gram_adapt__190c8dcab31b
