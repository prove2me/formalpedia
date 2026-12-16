-- Prove2me | Theorems.hex_72.hex_49.Thm_GlobalTheory_JetBCGen_eq_jet_of_isJetElt
-- name    : GlobalTheory.JetBCGen.eq_jet_of_isJetElt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:08:05.665175+00:00
-- url     : https://prove2.me/theorems/72498bf1-1da6-5c79-b521-19a56fffd7f5
-- title:
--   Jet BCGen: eq jet of is Jet Elt
-- statement:
--   The Jet BCGen construction uses the eq jet of is Jet Elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetFamilyPullbackSecond.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetFamilyPullbackSecond.lean#L82-L84

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_18.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetMorphismIsBaseChangeStatement
import Definitions.hex_4f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieFiltrationSpannedCorrespondenceStatement
import Definitions.hex_41.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieImageCorrespondenceStatement
import Definitions.hex_52.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFamilyPullbackSecond
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult DividedPowers GlobalTheory.LatJet
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.JetBCGen
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F} {R : Type} [CommRing R] {I : Type}
  [Fintype I] {n : ℕ} (J : JetRing R I n) {X : Obj F 𝔠 (Sp R)}
  {m : GrpMor (dp0 R) (𝟙 _) X.A J.κ (spMap J.π) X.A (algebraMap R J.B) (𝟙 _) (Over.Hom.left (𝟙 X.A))}
  (hm : m.IsBC) (N : I → Module.End R (HdR X.A))

theorem GlobalTheory.JetBCGen.eq_jet_of_isJetElt {x : HdR X.A} {d : Crys J.κ (spMap J.π) X.A} (h : IsJetElt J X N m x d) :
    d = jet J hm N x := by sorry
