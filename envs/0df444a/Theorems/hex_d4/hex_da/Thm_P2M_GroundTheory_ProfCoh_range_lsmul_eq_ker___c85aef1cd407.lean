-- Prove2me | Theorems.hex_d4.hex_da.Thm_P2M_GroundTheory_ProfCoh_range_lsmul_eq_ker___c85aef1cd407
-- name    : P2M_GroundTheory_ProfCoh_range_lsmul_eq_ker___c85aef1cd407
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:17.797621+00:00
-- url     : https://prove2.me/theorems/d4da3a18-3bf5-521e-995c-f4d46124b07a
-- title:
--   P2 M Ground Theory Prof Coh range lsmul eq ker   c85aef1cd407: P2 M Ground Theory Prof Coh range lsmul eq ker   c85aef1cd407
-- statement:
--   The P2 M Ground Theory Prof Coh range lsmul eq ker   c85aef1cd407 construction uses the P2 M Ground Theory Prof Coh range lsmul eq ker   c85aef1cd407 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/KummerSeq.lean#L75-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/KummerSeq.lean#L75-L87

import Mathlib
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Definitions.hex_14.hex_95.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_KummerSeq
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
open CategoryTheory
universe u
noncomputable section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) {T O : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep T] [IsDiscreteRep O]
  {n : ℕ} {f : T ⟶ O} {w : f ≫ (n • 𝟙 O) = 0} (hS : (ShortComplex.mk f (n • 𝟙 O) w).ShortExact)
include hS

theorem P2M_GroundTheory_ProfCoh_range_lsmul_eq_ker___c85aef1cd407 (i : ℕ) :
    LinearMap.range (LinearMap.lsmul ℤ (cohomology (Rep.res N.subtype O) i) (n : ℤ)) =
      LinearMap.ker (kummerResδ N hS i).toIntLinearMap := by sorry

alias «GroundTheory».«ProfCoh».«range_lsmul_eq_ker_δ» := P2M_GroundTheory_ProfCoh_range_lsmul_eq_ker___c85aef1cd407
