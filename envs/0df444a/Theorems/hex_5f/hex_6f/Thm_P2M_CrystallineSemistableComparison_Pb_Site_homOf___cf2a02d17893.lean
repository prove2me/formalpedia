-- Prove2me | Theorems.hex_5f.hex_6f.Thm_P2M_CrystallineSemistableComparison_Pb_Site_homOf___cf2a02d17893
-- name    : P2M_CrystallineSemistableComparison_Pb_Site_homOf___cf2a02d17893
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:36:52.755955+00:00
-- url     : https://prove2.me/theorems/5f6f687a-a724-5cb5-9043-0828f3c79455
-- title:
--   P2 M Crystalline Semistable Comparison Pb Site hom Of   cf2a02d17893: P2 M Crystalline Semistable Comparison Pb Site hom Of   cf2a02d17893
-- statement:
--   The P2 M Crystalline Semistable Comparison Pb Site hom Of   cf2a02d17893 construction uses the P2 M Crystalline Semistable Comparison Pb Site hom Of   cf2a02d17893 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/PolynomialSiteTraces/AdmissibleMap.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/PolynomialSiteTraces/AdmissibleMap.lean#L36-L36

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_2f.hex_6f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsDividedPowersAug
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_83.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsStdOfInjective
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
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

theorem P2M_CrystallineSemistableComparison_Pb_Site_homOf___cf2a02d17893 : (homOf T f J δ hJ hdp adm).φ = f := by sorry

alias «CrystallineSemistableComparison».«Pb».«Site».«homOf_φ» := P2M_CrystallineSemistableComparison_Pb_Site_homOf___cf2a02d17893
