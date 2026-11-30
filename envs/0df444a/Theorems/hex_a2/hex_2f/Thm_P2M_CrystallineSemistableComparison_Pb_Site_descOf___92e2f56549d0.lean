-- Prove2me | Theorems.hex_a2.hex_2f.Thm_P2M_CrystallineSemistableComparison_Pb_Site_descOf___92e2f56549d0
-- name    : P2M_CrystallineSemistableComparison_Pb_Site_descOf___92e2f56549d0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:36:27.493811+00:00
-- url     : https://prove2.me/theorems/a22ff074-0f69-5b29-a4bb-430dbc33b3aa
-- title:
--   P2 M Crystalline Semistable Comparison Pb Site desc Of   92e2f56549d0: P2 M Crystalline Semistable Comparison Pb Site desc Of   92e2f56549d0
-- statement:
--   The P2 M Crystalline Semistable Comparison Pb Site desc Of   92e2f56549d0 construction uses the P2 M Crystalline Semistable Comparison Pb Site desc Of   92e2f56549d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/PolynomialSiteTraces/AdmissibleMap.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/PolynomialSiteTraces/AdmissibleMap.lean#L54-L56

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_2f.hex_6f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsDividedPowersAug
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_83.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsStdOfInjective
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.PDA
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Site
variable {O : Type} [CommRing O] {R : Type} [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ}
  {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
variable (T : Thick (nlFun γ p X q κ)) {B : Type} [CommRing B] (f : T.B →+* B) (J : Ideal B) (δ : DividedPowers J)
    (hJ : T.J ≤ J.comap f) (hdp : IsDPMorphism T.δ δ f)
    (adm : (p ≠ 0 → IsNilpotent (p : B)) ∧ (p = 0 → IsNilpotent J))
variable {T f J δ hJ hdp adm}

theorem P2M_CrystallineSemistableComparison_Pb_Site_descOf___92e2f56549d0 {T' : Thick (nlFun γ p X q κ)} (φ : T ⟶ T') (g : B →+* T'.B) (hg : g.comp f = φ.φ)
    (hdp' : IsDPMorphism δ T'.δ g) (hle : J ≤ T'.J.comap g) :
    (descOf (hJ := hJ) (hdp := hdp) (adm := adm) φ g hg hdp' hle).φ = g := by sorry

alias «CrystallineSemistableComparison».«Pb».«Site».«descOf_φ» := P2M_CrystallineSemistableComparison_Pb_Site_descOf___92e2f56549d0
