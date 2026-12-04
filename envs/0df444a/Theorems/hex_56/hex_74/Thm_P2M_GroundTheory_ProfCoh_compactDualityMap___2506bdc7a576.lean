-- Prove2me | Theorems.hex_56.hex_74.Thm_P2M_GroundTheory_ProfCoh_compactDualityMap___2506bdc7a576
-- name    : P2M_GroundTheory_ProfCoh_compactDualityMap___2506bdc7a576
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:45:58.896508+00:00
-- url     : https://prove2.me/theorems/5674ab11-2d07-57ac-b3f7-38a6afd58daa
-- title:
--   P2 M Ground Theory Prof Coh compact Duality Map   2506bdc7a576: P2 M Ground Theory Prof Coh compact Duality Map   2506bdc7a576
-- statement:
--   The P2 M Ground Theory Prof Coh compact Duality Map   2506bdc7a576 construction uses the P2 M Ground Theory Prof Coh compact Duality Map   2506bdc7a576 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/Devissage.lean#L106-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/Devissage.lean#L106-L129

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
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
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G) (D : Rep.{u} (ULift.{u} ℤ) G)
  [IsDiscreteRep D] {N : ℕ}
variable {S : ShortComplex (Rep.{u} (ULift.{u} ℤ) G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] [Finite S.X₁] [Finite S.X₂] [Finite S.X₃]

theorem P2M_GroundTheory_ProfCoh_compactDualityMap___2506bdc7a576 {n : ℕ} (t : compactCohomologyRes φ D (n + 1) →+ ZMod N) (hS : S.ShortExact)
    (hT : (dualShortComplex D S).ShortExact) {r s : ℕ} (h₁ : r + 1 + s = n + 1)
    (h₀ : r + (s + 1) = n + 1) (q : cohomology S.X₃ r)
    (y : compactCohomologyRes φ (dualRep D S.X₁) s) :
    compactDualityMap φ D h₁ t S.X₁ ((δ hS r (r + 1) rfl).hom q) y =
      (-(-1 : ℤ) ^ s) • compactDualityMap φ D h₀ t S.X₃ q ((compactδRes φ hT s).hom y) := by sorry

alias «GroundTheory».«ProfCoh».«compactDualityMap_δ» := P2M_GroundTheory_ProfCoh_compactDualityMap___2506bdc7a576
