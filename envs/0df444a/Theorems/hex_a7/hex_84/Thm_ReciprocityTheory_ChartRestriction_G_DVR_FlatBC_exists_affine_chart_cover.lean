-- Prove2me | Theorems.hex_a7.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_exists_affine_chart_cover
-- name    : ReciprocityTheory.ChartRestriction.G.DVR.FlatBC.exists_affine_chart_cover
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:57:27.968939+00:00
-- url     : https://prove2.me/theorems/a784aa8c-3652-44cd-af1f-71adc9cd6a9f
-- title:
--   Flat BC: exists affine chart cover
-- statement:
--   The Flat BC construction uses the exists affine chart cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/FlatBCSec.lean#L76-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/FlatBCSec.lean#L76-L93

import Mathlib
import Definitions.hex_c4.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBTransport
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
open AlgebraicGeometry CategoryTheory TopologicalSpace ReciprocityTheory.ChartRestriction.G.Semi

theorem ReciprocityTheory.ChartRestriction.G.DVR.FlatBC.exists_affine_chart_cover {X : Scheme.{0}} [CompactSpace X] (L : LB X) (hL : L.IsLB) :
    ∃ (n : ℕ) (V : Fin n → X.Opens) (c : Fin n → L.ι), (∀ k, IsAffineOpen (V k)) ∧ (∀ k, V k ≤ L.U (c k)) ∧
      ⨆ k, V k = ⊤ := by sorry
