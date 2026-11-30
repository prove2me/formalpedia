-- Prove2me | Theorems.hex_9d.hex_3b.Thm_P2M_GroundTheory_ProfCoh_iCocycles_cyclesMap_cochainsComplex__e9749b1afaf3
-- name    : P2M_GroundTheory_ProfCoh_iCocycles_cyclesMap_cochainsComplex__e9749b1afaf3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:33:04.869307+00:00
-- url     : https://prove2.me/theorems/9d3b596c-b3e4-5150-8a19-befe93024e45
-- title:
--   P2 M Ground Theory Prof Coh i Cocycles cycles Map cochains Complex  e9749b1afaf3: P2 M Ground Theory Prof Coh i Cocycles cycles Map cochains Complex  e9749b1afaf3
-- statement:
--   The P2 M Ground Theory Prof Coh i Cocycles cycles Map cochains Complex  e9749b1afaf3 construction uses the P2 M Ground Theory Prof Coh i Cocycles cycles Map cochains Complex  e9749b1afaf3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/GroupCohomology.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/GroupCohomology.lean#L26-L29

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
variable {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] {p q n : ℕ}

theorem P2M_GroundTheory_ProfCoh_iCocycles_cyclesMap_cochainsComplex__e9749b1afaf3 (x : cocycles A p) :
    groupCohomology.iCocycles A p (HomologicalComplex.cyclesMap (cochainsComplexι A) p x) =
      cochainOf A (cocycleι A p x) := by sorry

alias «GroundTheory».«ProfCoh».«iCocycles_cyclesMap_cochainsComplexι» := P2M_GroundTheory_ProfCoh_iCocycles_cyclesMap_cochainsComplex__e9749b1afaf3
