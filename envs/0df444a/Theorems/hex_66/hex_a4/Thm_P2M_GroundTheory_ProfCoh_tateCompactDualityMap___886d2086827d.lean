-- Prove2me | Theorems.hex_66.hex_a4.Thm_P2M_GroundTheory_ProfCoh_tateCompactDualityMap___886d2086827d
-- name    : P2M_GroundTheory_ProfCoh_tateCompactDualityMap___886d2086827d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:27.287561+00:00
-- url     : https://prove2.me/theorems/66a40653-7268-5a0b-ad6d-cdbff2cc0e22
-- title:
--   P2 M Ground Theory Prof Coh tate Compact Duality Map   886d2086827d: P2 M Ground Theory Prof Coh tate Compact Duality Map   886d2086827d
-- statement:
--   The P2 M Ground Theory Prof Coh tate Compact Duality Map   886d2086827d construction uses the P2 M Ground Theory Prof Coh tate Compact Duality Map   886d2086827d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/DevissageNatural.lean#L210-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/DevissageNatural.lean#L210-L246

import Mathlib
import Definitions.hex_2f.hex_e3.Def_GroundTheory_ProfiniteCohomology_RealPlaces_DevissageDefs
import Definitions.hex_d7.hex_02.Def_GroundTheory_ProfiniteCohomology_RealPlaces_DevissageNatural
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
open CategoryTheory MonoidalCategory Limits GroundTheory.GroupCoh
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
  (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D] {N : ℕ}
  {S : ShortComplex (Rep.{u} (ULift.{u} ℤ) G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] [Finite S.X₁] [Finite S.X₂] [Finite S.X₃]

theorem P2M_GroundTheory_ProfCoh_tateCompactDualityMap___886d2086827d {n : ℕ} (t : tateCompactCohomologyRes φ ψ D (n + 1) →+ ZMod N)
    (hS : S.ShortExact) (hT : (dualShortComplex D S).ShortExact) {r s : ℕ}
    (h₁ : r + 1 + s = n + 1) (h₀ : r + (s + 1) = n + 1) (q : cohomology S.X₃ r)
    (y : tateCompactCohomologyRes φ ψ (dualRep D S.X₁) s) :
    tateCompactDualityMap φ ψ D h₁ t S.X₁ ((δ hS r (r + 1) rfl).hom q) y =
      (-(-1 : ℤ) ^ s) • tateCompactDualityMap φ ψ D h₀ t S.X₃ q ((tateCompactδRes φ ψ hT s).hom y) := by sorry

alias «GroundTheory».«ProfCoh».«tateCompactDualityMap_δ» := P2M_GroundTheory_ProfCoh_tateCompactDualityMap___886d2086827d
