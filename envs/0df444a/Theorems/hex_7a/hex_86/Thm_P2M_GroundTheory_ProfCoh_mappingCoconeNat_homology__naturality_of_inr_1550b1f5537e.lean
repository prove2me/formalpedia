-- Prove2me | Theorems.hex_7a.hex_86.Thm_P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology__naturality_of_inr_1550b1f5537e
-- name    : P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology__naturality_of_inr_1550b1f5537e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:37:58.251038+00:00
-- url     : https://prove2.me/theorems/7a869173-1d18-5594-943a-d967167b5316
-- title:
--   P2 M Ground Theory Prof Coh mapping Cocone Nat homology  naturality of inr 1550b1f5537e: P2 M Ground Theory Prof Coh mapping Cocone Nat homology  naturality of inr 1550b1f5537e
-- statement:
--   The P2 M Ground Theory Prof Coh mapping Cocone Nat homology  naturality of inr 1550b1f5537e construction uses the P2 M Ground Theory Prof Coh mapping Cocone Nat homology  naturality of inr 1550b1f5537e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyFormula/ConeHomotopy.lean#L92-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyFormula/ConeHomotopy.lean#L92-L96

import Mathlib
import Definitions.hex_d9.hex_f1.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeMap
import Definitions.hex_bb.hex_d8.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConeHomotopy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.mappingCoconeNat
variable {K L K' L' : CochainComplex (ModuleCat.{u} k) ℕ} {f : K ⟶ L} {f' : K' ⟶ L'}
  {α : K ⟶ K'} {β : L ⟶ L'}
open HomologicalComplex

theorem P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology__naturality_of_inr_1550b1f5537e (Φ : mappingCoconeNat f ⟶ mappingCoconeNat f')
    (hinr : inr f ≫ Φ = shiftNegOneMap β ≫ inr f') (n : ℕ) :
    homologyδ f n ≫ homologyMap Φ (n + 1) = homologyMap β n ≫ homologyδ f' n := by sorry

alias «GroundTheory».«ProfCoh».«mappingCoconeNat».«homologyδ_naturality_of_inr» := P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology__naturality_of_inr_1550b1f5537e
