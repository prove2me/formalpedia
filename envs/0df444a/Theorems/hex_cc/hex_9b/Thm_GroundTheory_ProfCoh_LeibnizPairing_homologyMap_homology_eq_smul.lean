-- Prove2me | Theorems.hex_cc.hex_9b.Thm_GroundTheory_ProfCoh_LeibnizPairing_homologyMap_homology_eq_smul
-- name    : GroundTheory.ProfCoh.LeibnizPairing.homologyMap_homology_eq_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T00:44:51.223605+00:00
-- url     : https://prove2.me/theorems/cc9b44a2-861d-511f-adb2-8fbcbc7bdc15
-- title:
--   Leibniz Pairing: homology Map homology eq smul
-- statement:
--   The Leibniz Pairing construction uses the homology Map homology eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L19-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L19-L35

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse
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
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k : Type u} [CommRing k] {M N P M' N' : CochainComplex (ModuleCat.{u} k) ℕ}

theorem GroundTheory.ProfCoh.LeibnizPairing.homologyMap_homology_eq_smul (μ₁ : LeibnizPairing M N P)
    (μ₂ : LeibnizPairing N' M' P) (F : P ⟶ P) (G : N ⟶ N') (H : M ⟶ M') (c : ℕ → ℕ → k)
    (hF : ∀ {r s n : ℕ} (h : r + s = n) (h' : s + r = n) (x : M.X r) (y : N.X s),
      (F.f n).hom (μ₁.μ h x y) = c r s • μ₂.μ h' ((G.f s).hom y) ((H.f r).hom x))
    {r s n : ℕ} (h : r + s = n) (h' : s + r = n) (x : M.homology r) (y : N.homology s) :
    (HomologicalComplex.homologyMap F n).hom (μ₁.homology h x y) =
      c r s • μ₂.homology h' ((HomologicalComplex.homologyMap G s).hom y)
        ((HomologicalComplex.homologyMap H r).hom x) := by sorry
