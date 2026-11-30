-- Prove2me | Theorems.hex_c2.hex_e7.Thm_CoverDenseAlt_exists_sec_of_flat_pull
-- name    : CoverDenseAlt.exists_sec_of_flat_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:31:23.503192+00:00
-- url     : https://prove2.me/theorems/c2e7612f-a994-469f-8799-5e422d921d26
-- title:
--   Cover Dense Alt: exists sec of flat pull
-- statement:
--   The Cover Dense Alt construction uses the exists sec of flat pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/ExistsSecOfFlatPull.lean#L21-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/ExistsSecOfFlatPull.lean#L21-L114

import Mathlib
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_a2.hex_1c.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsSecOfFlatPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct
open CoverDenseAlt
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR
  ReciprocityTheory.ChartRestriction.G.DVR.FlatBC ReciprocityTheory.ChartRestriction.G
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X X' : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of R)) (p' : X' ⟶ Spec (CommRingCat.of S)) (φ : X' ⟶ X)
  (H : IsPullback φ p' p (Spec.map (CommRingCat.ofHom (algebraMap R S))))
include H

theorem CoverDenseAlt.exists_sec_of_flat_pull [Module.Flat R S] [CompactSpace X]
    (hinter : ∀ U W : X.Opens, IsAffineOpen U → IsAffineOpen W → IsAffineOpen (U ⊓ W))
    (L : LB X) (hL : L.IsLB) (σ' : LB.Sec (L.pull φ)) (y : X') (hy : y ∈ Out.nonzeroLocus σ') :
    ∃ σ : LB.Sec L, φ y ∈ Out.nonzeroLocus σ := by sorry
