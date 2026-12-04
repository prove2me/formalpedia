-- Prove2me | Theorems.hex_cc.hex_cb.Thm_GroundTheory_ProfCoh_exists_coboundary_iff_of_mulEquiv
-- name    : GroundTheory.ProfCoh.exists_coboundary_iff_of_mulEquiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:02:31.942012+00:00
-- url     : https://prove2.me/theorems/cccb2737-be46-5b9f-8ce4-ff972cda84ee
-- title:
--   Prof Coh: exists coboundary iff of mul Equiv
-- statement:
--   The Prof Coh construction uses the exists coboundary iff of mul Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean#L156-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean#L156-L172

import Mathlib
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
import Definitions.hex_53.hex_e7.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_KummerCup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.KummerCupSupport
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory IntermediateField
attribute [local instance 2000] Rep.hV2

theorem GroundTheory.ProfCoh.exists_coboundary_iff_of_mulEquiv {Γ Γ' X : Type*} [Group Γ] [TopologicalSpace Γ] [Group Γ']
    [TopologicalSpace Γ'] [AddCommGroup X] (e : Γ' ≃* Γ) (he : Continuous e) (he' : Continuous e.symm)
    (ρ : Γ → X → X) (ρ' : Γ' → X → X) (hρ : ∀ g x, ρ (e g) x = ρ' g x)
    (c : Γ → Γ → X) (c' : Γ' → Γ' → X) (hc : ∀ g h, c (e g) (e h) = c' g h) :
    (∃ f : Γ → X, IsLocallyConstant f ∧ ∀ g h, c g h = ρ g (f h) - f (g * h) + f g) ↔
      ∃ f : Γ' → X, IsLocallyConstant f ∧ ∀ g h, c' g h = ρ' g (f h) - f (g * h) + f g := by sorry
