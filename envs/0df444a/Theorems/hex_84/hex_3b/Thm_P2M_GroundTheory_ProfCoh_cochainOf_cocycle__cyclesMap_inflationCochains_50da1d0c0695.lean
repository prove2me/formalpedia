-- Prove2me | Theorems.hex_84.hex_3b.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cyclesMap_inflationCochains_50da1d0c0695
-- name    : P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cyclesMap_inflationCochains_50da1d0c0695
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:33:14.357149+00:00
-- url     : https://prove2.me/theorems/843bae50-4be6-5901-b490-69950b527560
-- title:
--   P2 M Ground Theory Prof Coh cochain Of cocycle  cycles Map inflation Cochains 50da1d0c0695: P2 M Ground Theory Prof Coh cochain Of cocycle  cycles Map inflation Cochains 50da1d0c0695
-- statement:
--   The P2 M Ground Theory Prof Coh cochain Of cocycle  cycles Map inflation Cochains 50da1d0c0695 construction uses the P2 M Ground Theory Prof Coh cochain Of cocycle  cycles Map inflation Cochains 50da1d0c0695 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/GroupCohomology.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/GroupCohomology.lean#L43-L49

import Mathlib
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_c1.hex_65.Def_GroundTheory_ProfiniteCohomology_ColimitDefs
import Definitions.hex_75.hex_13.Def_GroundTheory_TateCohomology_CupProduct
import Definitions.hex_97.hex_cf.Def_GroundTheory_ProfiniteCohomology_CupProducts_GroupCohomology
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
open CategoryTheory MonoidalCategory TensorProduct
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (U : OpenNormalSubgroup G) {p q n : ℕ}

theorem P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cyclesMap_inflationCochains_50da1d0c0695 (A : Rep.{u} k G) [IsDiscreteRep A]
    (z : groupCohomology.cocycles (A.quotientToInvariants (U : Subgroup G)) p) :
    cochainOf A (cocycleι A p (HomologicalComplex.cyclesMap (inflationCochains A U) p z)) =
      fun g => (groupCohomology.iCocycles (A.quotientToInvariants (U : Subgroup G)) p z
        (fun i => (g i : G ⧸ (U : Subgroup G))) : A) := by sorry

alias «GroundTheory».«ProfCoh».«cochainOf_cocycleι_cyclesMap_inflationCochains» := P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cyclesMap_inflationCochains_50da1d0c0695
