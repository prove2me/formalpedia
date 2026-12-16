-- Prove2me | Theorems.hex_bd.hex_af.Thm_GlobalTheory_PullDegTop_act_iff
-- name    : GlobalTheory.PullDegTop.act_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:30:19.386483+00:00
-- url     : https://prove2.me/theorems/bdafe07c-949b-5590-b3ca-7ab9bb64fc46
-- title:
--   Pull Deg Top: act iff
-- statement:
--   The Pull Deg Top construction uses the act iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiUnitOnUniv.lean#L59-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiUnitOnUniv.lean#L59-L77

import Mathlib
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_c9.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegCompData
import Definitions.hex_04.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegOfValWOpen
import Definitions.hex_55.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnOfPsiOn
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Definitions.hex_fe.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnUniv
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_0b.hex_30.Thm_GlobalTheory_UT_EndBaseChange_act_iff
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PullDegTop
open GlobalTheory.ArcPull GlobalTheory.ArcQ
open GlobalTheory.PsiEvenPull (proj)
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']

theorem GlobalTheory.PullDegTop.act_iff {φ : R →+* R'} {D : DegPre R} {D' : DegPre R'} (h : IsPullDeg φ D D') (f : D.P.A ⟶ D.P.A)
    (f' : D'.P.A ⟶ D'.P.A) :
    f' ≫ h.e.hom = h.e.hom ≫ (Over.pullback (specOf φ)).map f ↔ f'.left ≫ proj h = proj h ≫ f.left := by sorry
