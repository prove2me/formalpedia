-- Prove2me | Theorems.hex_6d.hex_f8.Thm_GroundTheory_ProfCoh_bijective_compactDualityMap_of_primePow
-- name    : GroundTheory.ProfCoh.bijective_compactDualityMap_of_primePow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:51:21.761099+00:00
-- url     : https://prove2.me/theorems/6df85066-4f1b-5b19-aee6-5353bdf55872
-- title:
--   Prof Coh: bijective compact Duality Map of prime Pow
-- statement:
--   The Prof Coh construction uses the bijective compact Duality Map of prime Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/Primary.lean#L200-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/Primary.lean#L200-L256

import Mathlib
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b6.hex_48.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Primary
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
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
variable {N : ℕ} [NeZero N] (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
  (t : compactCohomologyRes φ D 3 →+ ZMod N)
  (Dp : ℕ → Rep.{u} (ULift.{u} ℤ) G) [∀ p, IsDiscreteRep (Dp p)]
  (tp : ∀ p, compactCohomologyRes φ (Dp p) 3 →+ ZMod (p ^ N.factorization p))
  (jp : ∀ p, Dp p ⟶ D)

theorem GroundTheory.ProfCoh.bijective_compactDualityMap_of_primePow (hD : Nonempty (D ≃+ ZMod N))
    (hDp : ∀ p ∈ N.primeFactors, Nonempty (Dp p ≃+ ZMod (p ^ N.factorization p)))
    (hjp : ∀ p ∈ N.primeFactors, Function.Injective (jp p).hom)
    (htp : ∀ p ∈ N.primeFactors, ∀ z, zmodToQZ N (t ((compactCohomologyResMap φ (jp p) 3).hom z)) =
      zmodToQZ (p ^ N.factorization p) (tp p z))
    (hφp : ∀ p ∈ N.primeFactors, ∀ (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M],
      (∀ m : M, p ^ N.factorization p • m = 0) → ∀ {r s : ℕ} (h : r + s = 3),
        Function.Bijective (compactDualityMap φ (Dp p) h (tp p) M))
    (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M] (hM : ∀ m : M, N • m = 0) {r s : ℕ}
    (h : r + s = 3) : Function.Bijective (compactDualityMap φ D h t M) := by sorry
