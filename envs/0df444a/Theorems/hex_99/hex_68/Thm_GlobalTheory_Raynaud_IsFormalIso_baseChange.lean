-- Prove2me | Theorems.hex_99.hex_68.Thm_GlobalTheory_Raynaud_IsFormalIso_baseChange
-- name    : GlobalTheory.Raynaud.IsFormalIso.baseChange
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:10:42.408208+00:00
-- url     : https://prove2.me/theorems/9968faf7-fa25-5672-b50f-6d633e7173bd
-- title:
--   Is Formal Iso: base Change
-- statement:
--   The Is Formal Iso construction uses the base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/HenselianLocalRingOfIsAdicComplete.lean#L48-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/HenselianLocalRingOfIsAdicComplete.lean#L48-L90

import Mathlib
import Definitions.hex_a8.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ConstGen
import Definitions.hex_ed.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThickTransComp
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Raynaud
variable {R : Type} [CommRing R] (I : Ideal R)
variable {I}

theorem GlobalTheory.Raynaud.IsFormalIso.baseChange {G Gt : Over (Sp R)} [GrpObj G] [GrpObj Gt]
    {ψ : ∀ e : ℕ, (thickObj R I e G).left ⟶ Gt.left} (h : IsFormalIso I G Gt ψ)
    {R' : Type} [CommRing R'] {I' : Ideal R'} (φ : R →+* R') (hI : I ≤ I'.comap φ)
    {G' Gt' : Over (Sp R')} [GrpObj G'] [GrpObj Gt'] {F : G'.left ⟶ G.left} {Ft : Gt'.left ⟶ Gt.left}
    (hF : IsGrpPullback G' G (spMap φ) F) (hFt : IsGrpPullback Gt' Gt (spMap φ) Ft) :
    ∃ ψ', IsFormalIso I' G' Gt' ψ' ∧ ∀ e (u : (thickObj R' I' e G').left ⟶ (thickObj R I e G).left),
      u ≫ pullback.fst G.hom (thick R I e) = pullback.fst G'.hom (thick R' I' e) ≫ F → ψ' e ≫ Ft = u ≫ ψ e := by sorry
