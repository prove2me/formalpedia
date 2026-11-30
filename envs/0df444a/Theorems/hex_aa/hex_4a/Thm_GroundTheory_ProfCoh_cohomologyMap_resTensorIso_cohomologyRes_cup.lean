-- Prove2me | Theorems.hex_aa.hex_4a.Thm_GroundTheory_ProfCoh_cohomologyMap_resTensorIso_cohomologyRes_cup
-- name    : GroundTheory.ProfCoh.cohomologyMap_resTensorIso_cohomologyRes_cup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:31:42.376575+00:00
-- url     : https://prove2.me/theorems/aa4a30e9-f115-5525-8869-8a29d1f27040
-- title:
--   Prof Coh: cohomology Map res Tensor Iso cohomology Res cup
-- statement:
--   The Prof Coh construction uses the cohomology Map res Tensor Iso cohomology Res cup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Functoriality.lean#L111-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Functoriality.lean#L111-L128

import Mathlib
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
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
open CategoryTheory MonoidalCategory TensorProduct groupCohomology GroundTheory.GroupCoh
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
variable {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] {p q n : ℕ}

theorem GroundTheory.ProfCoh.cohomologyMap_resTensorIso_cohomologyRes_cup (S : Subgroup G) (h : p + q = n)
    (x : cohomology A p) (y : cohomology B q) :
    cohomologyMap (resTensorIso S.subtype A B).hom n (cohomologyRes (A ⊗ B) S n (cup h x y)) =
      cup h (cohomologyRes A S p x) (cohomologyRes B S q y) := by sorry
