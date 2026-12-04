-- Prove2me | Theorems.hex_d5.hex_2b.Thm_GlobalTheory_JSW_SphVec_map_mem_twKer
-- name    : GlobalTheory.JSW.SphVec.map_mem_twKer
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:49:13.61602+00:00
-- url     : https://prove2.me/theorems/d52bb66e-191b-570e-85f8-f0c453e2baaf
-- title:
--   Sph Vec: map mem tw Ker
-- statement:
--   The Sph Vec construction uses the map mem tw Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalSphericalVectorOfSatakeFamily.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalSphericalVectorOfSatakeFamily.lean#L16-L23

import Mathlib
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_42.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFixedOfMemISup
import Definitions.hex_01.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalTranslationCompCommutingOperator
import Definitions.hex_69.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalSphericalVectorOfSatakeFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.SphVec
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.LFun

theorem GlobalTheory.JSW.SphVec.map_mem_twKer {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} {K : Subgroup G}
    (S : V →ₗ[ℂ] W) (hS : ∀ h v, S (ρ h v) = σ h (S v)) {v : V} (hv : v ∈ twKer ρ K 1) : S v ∈ twKer σ K 1 := by sorry
