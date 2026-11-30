-- Prove2me | Theorems.hex_d2.hex_05.Thm_GroundTheory_ProfCoh_mappingCoconeNat_isIso_homologyMap_mapOfHomotopy
-- name    : GroundTheory.ProfCoh.mappingCoconeNat.isIso_homologyMap_mapOfHomotopy
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:20:19.097909+00:00
-- url     : https://prove2.me/theorems/d205ccf7-92d1-5627-8ef8-7142ce47384f
-- title:
--   mapping Cocone Nat: is Iso homology Map map Of Homotopy
-- statement:
--   The mapping Cocone Nat construction uses the is Iso homology Map map Of Homotopy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyFormula/ConeHomotopy.lean#L185-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyFormula/ConeHomotopy.lean#L185-L189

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

theorem GroundTheory.ProfCoh.mappingCoconeNat.isIso_homologyMap_mapOfHomotopy (h : Homotopy (f ≫ β) (α ≫ f'))
    (hα : ∀ n, IsIso (homologyMap α n)) (hβ : ∀ n, IsIso (homologyMap β n)) (n : ℕ) :
    IsIso (homologyMap (mapOfHomotopy h) n) := by sorry
