-- Prove2me | Theorems.hex_b5.hex_25.Thm_GroundTheory_ProfCoh_coindDualHom_hom_apply
-- name    : GroundTheory.ProfCoh.coindDualHom_hom_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:17:45.392938+00:00
-- url     : https://prove2.me/theorems/b52508c0-7966-508a-8c78-0a99614171bc
-- title:
--   Prof Coh: coind Dual Hom hom apply
-- statement:
--   The Prof Coh construction uses the coind Dual Hom hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/InducedDual.lean#L187-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/InducedDual.lean#L187-L192

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
import Definitions.hex_88.hex_9d.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_InducedDual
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
variable {k Γ : Type u} [CommRing k] [Group Γ] (W : Subgroup Γ) (V : Type u) [AddCommGroup V]
  [Module k V]
variable (D : Rep.{u} k Γ)
variable [W.FiniteIndex]
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

theorem GroundTheory.ProfCoh.coindDualHom_hom_apply
    (μ : Rep.coind W.subtype (dualRep (Rep.res W.subtype D) (Rep.trivial k W V)))
    (f : Rep.coind W.subtype (Rep.trivial k W V)) :
    ((coindDualHom W V D).hom μ : Rep.coind W.subtype (Rep.trivial k W V) →ₗ[k] D) f =
      (coindTrace W D).hom ((coindDualPairing W V D).hom (f ⊗ₜ[k] μ)) := by sorry
