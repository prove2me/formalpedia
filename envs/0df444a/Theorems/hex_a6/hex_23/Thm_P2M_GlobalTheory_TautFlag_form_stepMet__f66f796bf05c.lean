-- Prove2me | Theorems.hex_a6.hex_23.Thm_P2M_GlobalTheory_TautFlag_form_stepMet__f66f796bf05c
-- name    : P2M_GlobalTheory_TautFlag_form_stepMet__f66f796bf05c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:05:44.070418+00:00
-- url     : https://prove2.me/theorems/a6239627-f4d7-51ca-91e9-326ac17115d7
-- title:
--   P2 M Global Theory Taut Flag form step Met  f66f796bf05c: P2 M Global Theory Taut Flag form step Met  f66f796bf05c
-- statement:
--   The P2 M Global Theory Taut Flag form step Met  f66f796bf05c construction uses the P2 M Global Theory Taut Flag form step Met  f66f796bf05c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TautologicalInnerProductLift.lean#L282-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TautologicalInnerProductLift.lean#L282-L285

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

theorem P2M_GlobalTheory_TautFlag_form_stepMet__f66f796bf05c {V : (PSpace ℤ 1).Opens} (a b : Γ(K, V)) {y : CxPts (PSpace.str ℤ 1) σ}
    (hy : y ∈ ptsIn (PSpace.str ℤ 1) σ V) :
    ((stdH.h.stepMet flag 0).met σ).form a b y = (metE σ).form ((kernel.ι quotMap).app V a) ((kernel.ι quotMap).app V b) y := by sorry

alias «GlobalTheory».«TautFlag».«form_stepMet₀» := P2M_GlobalTheory_TautFlag_form_stepMet__f66f796bf05c
