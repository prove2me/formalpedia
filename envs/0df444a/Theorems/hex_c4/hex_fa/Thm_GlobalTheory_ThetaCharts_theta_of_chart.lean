-- Prove2me | Theorems.hex_c4.hex_fa.Thm_GlobalTheory_ThetaCharts_theta_of_chart
-- name    : GlobalTheory.ThetaCharts.theta_of_chart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:40:41.980261+00:00
-- url     : https://prove2.me/theorems/c4fa133b-179a-5dc3-ae2a-af3c774e4765
-- title:
--   Theta Charts: theta of chart
-- statement:
--   The Theta Charts construction uses the theta of chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsCharts.lean#L208-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsCharts.lean#L208-L222

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_ac.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapComp
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_1b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModNOfDvdModulus
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenWeilIsIff
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_f8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTateIsoZetaEq
import Definitions.hex_65.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCharts
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ThetaCharts
open GlobalTheory.LevCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {S : Scheme.{0}}
variable {l : Geo.Tor.Level H} {B : Type} [CommRing B] {b : Base l B} {s₀ : S ⟶ Sp B}

theorem GlobalTheory.ThetaCharts.theta_of_chart (hB : SecBaseChangeAnySt) (o₀ : Obj D l b s₀) {m : ℕ} (hm : Odd m) {R : Type} [CommRing R]
    {x' : Sp R ⟶ S} {z : D.La → (Over.mk x' ⟶ o₀.t.G)} {v : D.La → Γ(Sp R, ⊤)}
    (hv : IsThetaPt (objPolAV o₀) m (T := Over.mk x') z v) {K : Type} [Field K] {y : Sp K ⟶ S} {o : Full D K}
    {φ : o.P.A.left ⟶ o₀.t.G.left} (h : IsFibre o₀.t y o φ) (f : R →+* K) (hf : spMap f ≫ x' = y)
    (hz : ∀ a, spMap f ≫ (z a).left = (o.I.ev (m ^ 2) a).left ≫ φ) :
    o.Theta m fun a => f ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom (v a)) := by sorry
