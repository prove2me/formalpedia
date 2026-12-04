-- Prove2me | Theorems.hex_d9.hex_d4.Thm_GroundTheory_ProfCoh_ptLocalPairing_apply
-- name    : GroundTheory.ProfCoh.ptLocalPairing_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:42:43.16549+00:00
-- url     : https://prove2.me/theorems/d9d41459-fdef-56cb-8aa9-b2d808b489ca
-- title:
--   Prof Coh: pt Local Pairing apply
-- statement:
--   The Prof Coh construction uses the pt Local Pairing apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero.lean#L103-L107

import Mathlib
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_29.hex_2e.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero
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
variable (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
  (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]
variable (inv : ∀ v, cohomology (Rep.res (φ v).toMonoidHom D) 2 →+ QZ)

theorem GroundTheory.ProfCoh.ptLocalPairing_apply (v : ι) {r s : ℕ} (h : r + s = 2)
    (ξ : cohomology (Rep.res (φ v).toMonoidHom M) r)
    (η : cohomology (Rep.res (φ v).toMonoidHom (dualRep D M)) s) :
    ptLocalPairing φ D M inv v h ξ η = inv v (cupPairing (ptLocalEval φ D M v) h ξ η) := by sorry
