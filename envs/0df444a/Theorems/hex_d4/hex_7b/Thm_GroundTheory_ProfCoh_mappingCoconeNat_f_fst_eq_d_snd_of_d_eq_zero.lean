-- Prove2me | Theorems.hex_d4.hex_7b.Thm_GroundTheory_ProfCoh_mappingCoconeNat_f_fst_eq_d_snd_of_d_eq_zero
-- name    : GroundTheory.ProfCoh.mappingCoconeNat.f_fst_eq_d_snd_of_d_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T23:45:48.561089+00:00
-- url     : https://prove2.me/theorems/d47bbaea-6118-5225-8766-bb074550975d
-- title:
--   mapping Cocone Nat: f fst eq d snd of d eq zero
-- statement:
--   The mapping Cocone Nat construction uses the f fst eq d snd of d eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConeProduct.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConeProduct.lean#L22-L29

import Mathlib
import Definitions.hex_1d.hex_72.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConePairing
import Definitions.hex_bb.hex_d8.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConeHomotopy
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.mappingCoconeNat
variable {K L : CochainComplex (ModuleCat.{u} k) ℕ} (f : K ⟶ L)

theorem GroundTheory.ProfCoh.mappingCoconeNat.f_fst_eq_d_snd_of_d_eq_zero {n : ℕ} (p : (mappingCoconeNat f).X (n + 1))
    (hp : ((mappingCoconeNat f).d (n + 1) (n + 1 + 1)).hom p = 0) :
    (f.f (n + 1)).hom p.1 = (L.d n (n + 1)).hom (p.2 : L.X n) := by sorry
