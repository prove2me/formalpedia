-- Prove2me | Theorems.hex_4b.hex_79.Thm_GroundTheory_ProfCoh_isLocallyConstant_zmodCocycleHom
-- name    : GroundTheory.ProfCoh.isLocallyConstant_zmodCocycleHom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:07:51.774405+00:00
-- url     : https://prove2.me/theorems/4b79c5ce-c2e7-50c0-b045-b1427eb0fb55
-- title:
--   Prof Coh: is Locally Constant zmod Cocycle Hom
-- statement:
--   The Prof Coh construction uses the is Locally Constant zmod Cocycle Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/Bockstein.lean#L223-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/Bockstein.lean#L223-L226

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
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
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ)
variable {G n}

theorem GroundTheory.ProfCoh.isLocallyConstant_zmodCocycleHom (z : cocycles (zmodRep.{0} G n) 1) :
    IsLocallyConstant (zmodCocycleHom z) := by sorry
