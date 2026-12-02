-- Prove2me | Theorems.hex_87.hex_a0.Thm_P2M_GroundTheory_ProfCoh___cup_of_shortExact_tensorLeft_c93931c188f5
-- name    : P2M_GroundTheory_ProfCoh___cup_of_shortExact_tensorLeft_c93931c188f5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:38:13.156051+00:00
-- url     : https://prove2.me/theorems/87a0060c-1c8a-5e29-89c8-1f418adeab5c
-- title:
--   P2 M Ground Theory Prof Coh   cup of short Exact tensor Left c93931c188f5: P2 M Ground Theory Prof Coh   cup of short Exact tensor Left c93931c188f5
-- statement:
--   The P2 M Ground Theory Prof Coh   cup of short Exact tensor Left c93931c188f5 construction uses the P2 M Ground Theory Prof Coh   cup of short Exact tensor Left c93931c188f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/ExistsCocycleMapFEqD.lean#L157-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/ExistsCocycleMapFEqD.lean#L157-L195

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

theorem P2M_GroundTheory_ProfCoh___cup_of_shortExact_tensorLeft_c93931c188f5 (hS : S.ShortExact)
    (hSB : (S.map (tensorLeft B)).ShortExact) {p p' q n n' : ℕ} (hp : p + 1 = p')
    (hn : n + 1 = n') (h : q + p = n) (h' : q + p' = n') (y : cohomology B q)
    (x : cohomology S.X₃ p) :
    δ hSB n n' hn (cup h y x) = (-1 : k) ^ q • cup h' y (δ hS p p' hp x) := by sorry

alias «GroundTheory».«ProfCoh».«δ_cup_of_shortExact_tensorLeft» := P2M_GroundTheory_ProfCoh___cup_of_shortExact_tensorLeft_c93931c188f5
