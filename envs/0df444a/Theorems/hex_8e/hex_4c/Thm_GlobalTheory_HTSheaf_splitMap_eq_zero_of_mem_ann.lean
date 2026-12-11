-- Prove2me | Theorems.hex_8e.hex_4c.Thm_GlobalTheory_HTSheaf_splitMap_eq_zero_of_mem_ann
-- name    : GlobalTheory.HTSheaf.splitMap_eq_zero_of_mem_ann
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:23:55.819438+00:00
-- url     : https://prove2.me/theorems/8e4c5f50-f0dc-56a5-b9f2-31c2654468ed
-- title:
--   HTSheaf: split Map eq zero of mem ann
-- statement:
--   The HTSheaf construction uses the split Map eq zero of mem ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SplitMapEqZeroOfMemAnn.lean#L162-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SplitMapEqZeroOfMemAnn.lean#L162-L167

import Mathlib
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PairVEqZeroOfMemLieSpan
import Definitions.hex_9a.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsFiniteQCHomModOfExact
import Definitions.hex_15.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EpsZeroCompOfIsTanAtG
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_91.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppLESecEpsZeroEpsFn
import Definitions.hex_c7.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSurjective
import Definitions.hex_81.hex_49.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SplitMapEqZeroOfMemAnn
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_a9.hex_ff.Thm_GlobalTheory_FlagMod_resG_resG
import Theorems.hex_d2.hex_ed.Thm_GlobalTheory_KS_VertReg_resG_resG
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
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (IsFiniteQC pullbackSections freeModule sectionsHom freeBasis)
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.DualPull
open GlobalTheory.LocM (modN modNMap π_modNMap nsmul_id_modN)
open GlobalTheory GlobalTheory.HTSheaf
variable {R O ι : Type} [CommRing R] [CommRing O] (σ : ι → O →+* R)
open EigenSplit
variable {σ}

theorem GlobalTheory.HTSheaf.splitMap_eq_zero_of_mem_ann [IsDomain R] {i k : ι} (h : σ k ≠ σ i) {x : R ⊗[ℤ] O} (hx : x ∈ ann (σ i)) :
    splitMap σ x k = 0 := by sorry
