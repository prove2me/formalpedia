-- Prove2me | Theorems.hex_7d.hex_03.Thm_GlobalTheory_Poinc_FibLat_ExtNear_exists_valAt
-- name    : GlobalTheory.Poinc.FibLat.ExtNear.exists_valAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:49:32.597113+00:00
-- url     : https://prove2.me/theorems/7d0386b8-e1ec-5d7d-9c09-38969f2cfd91
-- title:
--   Ext Near: exists val At
-- statement:
--   The Ext Near construction uses the exists val At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTorPartTorusExtension.lean#L127-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTorPartTorusExtension.lean#L127-L134

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationTorusMonoAndFactor
import Definitions.hex_90.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonFieldOfFieldPointsSamePoint
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorPartTorusExtension
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_6f.hex_2b.Thm_GlobalTheory_OneBasis_exists_valAt
import Theorems.hex_fb.hex_2f.Thm_GlobalTheory_ZH_SecComb_exists_valAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.TorusPart
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.FibLat
open GlobalTheory.SplitTorus (torusMap bcMap)
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {G : Over M.Z}

theorem GlobalTheory.Poinc.FibLat.ExtNear.exists_valAt {gγ : Over.mk M.pt ⟶ G} {A : Type} [CommRing A] [IsLocalRing A] (s : Sp A ⟶ M.Z)
    (h : ExtNear gγ (s (closedPoint A))) : ∃ v, ValAt gγ s v := by sorry
