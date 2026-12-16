-- Prove2me | Theorems.hex_6a.hex_3d.Thm_GlobalTheory_Mum_IntFam_exists_toric_rank_one
-- name    : GlobalTheory.Mum.IntFam.exists_toric_rank_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:57:10.815665+00:00
-- url     : https://prove2.me/theorems/6a3d82ed-3e7a-5dfe-b287-232d67eb93cd
-- title:
--   Int Fam: exists toric rank one
-- statement:
--   The Int Fam construction uses the exists toric rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsLeadOfUnif.lean#L181-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsLeadOfUnif.lean#L181-L186

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLinearHomPull
import Definitions.hex_13.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaArc
import Definitions.hex_71.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotIsThetaOfNonunit
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_8f.hex_2c.Thm_GlobalTheory_Mum_LabCover_exists_toric_rank_one
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {D : DegData R (maximalIdeal R)}
attribute [instance] Trait.grp Trait.comm

theorem GlobalTheory.Mum.IntFam.exists_toric_rank_one : ∃ (D : DegData (PowerSeries ℚ) (maximalIdeal (PowerSeries ℚ)))
    (F : IntFam (maximalIdeal (PowerSeries ℚ)) D.toPre 1), Module.finrank ℤ D.toPre.X = 1 ∧ F.Lead 0 (F.f 0) ∧
      ¬ VanMod (maximalIdeal (PowerSeries ℚ)) (F.f 0) 0 := by sorry
