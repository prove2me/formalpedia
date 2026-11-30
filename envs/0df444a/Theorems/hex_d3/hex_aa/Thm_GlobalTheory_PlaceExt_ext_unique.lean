-- Prove2me | Theorems.hex_d3.hex_aa.Thm_GlobalTheory_PlaceExt_ext_unique
-- name    : GlobalTheory.PlaceExt.ext_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T02:50:34.262989+00:00
-- url     : https://prove2.me/theorems/d3aad50c-ad27-527a-ae6f-d2405abc45da
-- title:
--   Place Ext: ext unique
-- statement:
--   The Place Ext construction uses the ext unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemIntegralClosureOfMemSpan.lean#L72-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemIntegralClosureOfMemSpan.lean#L72-L83

import Mathlib
import Definitions.hex_9e.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_ValuationResidueLemmas
import Definitions.hex_ae.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AlgebraMapOLInjective
import Definitions.hex_4a.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAC
import Definitions.hex_0c.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderStatement
import Definitions.hex_55.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemIntegralClosureOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.T0
open scoped TensorProduct
open GlobalTheory
open GlobalTheory.PlaceExt
variable {L A : Type*} [Field L] [CommRing A]
variable (ι : L →+* A) (S : Subring A) (π : L) (w : AddValuation L (WithTop ℤ))

theorem GlobalTheory.PlaceExt.ext_unique (hw : 1 ≤ w π)
    (happ : ∀ (x : A) (m : ℕ), ∃ l, ∃ b ∈ S, x - ι l = ι π ^ m * b)
    (u u' : AddValuation A (WithTop ℤ)) (hu : ∀ l, u (ι l) = w l) (hu' : ∀ l, u' (ι l) = w l)
    (h0 : ∀ b ∈ S, 0 ≤ u b) (h0' : ∀ b ∈ S, 0 ≤ u' b) : u = u' := by sorry
