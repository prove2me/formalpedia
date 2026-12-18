-- Prove2me | Theorems.hex_5d.hex_12.Thm_GlobalTheory_DefOverIntegral_mem_of_isIntegral
-- name    : GlobalTheory.DefOverIntegral.mem_of_isIntegral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:23:44.319126+00:00
-- url     : https://prove2.me/theorems/5d12a064-0256-5dcf-9832-68e970f506f4
-- title:
--   Def Over Integral: mem of is Integral
-- statement:
--   The Def Over Integral construction uses the mem of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointDefinedOverSubfieldOfIsIntegralHom.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointDefinedOverSubfieldOfIsIntegralHom.lean#L17-L24

import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_1c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointDefinedOverSubfieldOfIsIntegralHom
import Theorems.hex_66.hex_e4.Thm_GlobalTheory_ArcSeries_mem_of_isIntegral
import Theorems.hex_28.hex_31.Thm_GlobalTheory_CentredPlace_mem_of_isIntegral
import Theorems.hex_35.hex_60.Thm_GlobalTheory_CoeffRings_mem_of_isIntegral
import Theorems.hex_64.hex_10.Thm_GlobalTheory_GeomIrr_mem_of_isIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefOverIntegral

theorem GlobalTheory.DefOverIntegral.mem_of_isIntegral {K : Type} [Field K] (k₀ : Subfield K) (hk : IsAlgClosed k₀) {x : K}
    (hx : IsIntegral k₀ x) : x ∈ k₀ := by sorry
