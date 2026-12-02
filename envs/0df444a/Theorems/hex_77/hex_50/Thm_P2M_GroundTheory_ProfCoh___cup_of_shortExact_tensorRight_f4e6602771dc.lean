-- Prove2me | Theorems.hex_77.hex_50.Thm_P2M_GroundTheory_ProfCoh___cup_of_shortExact_tensorRight_f4e6602771dc
-- name    : P2M_GroundTheory_ProfCoh___cup_of_shortExact_tensorRight_f4e6602771dc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:38:29.041699+00:00
-- url     : https://prove2.me/theorems/775077df-22fe-5b9f-b50f-7f13980bfe68
-- title:
--   P2 M Ground Theory Prof Coh   cup of short Exact tensor Right f4e6602771dc: P2 M Ground Theory Prof Coh   cup of short Exact tensor Right f4e6602771dc
-- statement:
--   The P2 M Ground Theory Prof Coh   cup of short Exact tensor Right f4e6602771dc construction uses the P2 M Ground Theory Prof Coh   cup of short Exact tensor Right f4e6602771dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/ExistsCocycleMapFEqD.lean#L101-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/ExistsCocycleMapFEqD.lean#L101-L137

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_ca.hex_ec.Def_GroundTheory_ProfiniteCohomology_CupProducts_ExistsCocycleMapFEqD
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
open CategoryTheory MonoidalCategory groupCohomology GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] (B : Rep.{u} k G) [IsDiscreteRep B]
variable {B}

theorem P2M_GroundTheory_ProfCoh___cup_of_shortExact_tensorRight_f4e6602771dc (hS : S.ShortExact)
    (hSB : (S.map (tensorRight B)).ShortExact) {p p' q n n' : ℕ} (hp : p + 1 = p')
    (hn : n + 1 = n') (h : p + q = n) (h' : p' + q = n') (x : cohomology S.X₃ p)
    (y : cohomology B q) :
    δ hSB n n' hn (cup h x y) = cup h' (δ hS p p' hp x) y := by sorry

alias «GroundTheory».«ProfCoh».«δ_cup_of_shortExact_tensorRight» := P2M_GroundTheory_ProfCoh___cup_of_shortExact_tensorRight_f4e6602771dc
