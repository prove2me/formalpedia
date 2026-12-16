-- Prove2me | Theorems.hex_49.hex_1b.Thm_GlobalTheory_Poinc_Tors_Translate_exists_act_value
-- name    : GlobalTheory.Poinc.Tors.Translate.exists_act_value
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:01:57.411486+00:00
-- url     : https://prove2.me/theorems/491b199b-d681-5dbd-99e0-fb2d78cf43f3
-- title:
--   Translate: exists act value
-- statement:
--   The Translate construction uses the exists act value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionTranslateLiesOverProductTorsionFra.lean#L77-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionTranslateLiesOverProductTorsionFra.lean#L77-L113

import Mathlib
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_7a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TxFrameTranslate
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
import Definitions.hex_73.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QkToAkULevelField
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionTranslateLiesOverProductTorsionFra
import Theorems.hex_88.hex_8e.Thm_GlobalTheory_UT_EvalLevel_exists_act_value

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Tors GlobalTheory.Poinc.Tors.Translate
open GlobalTheory.UT.CoefBasic GlobalTheory.AdicSum GlobalTheory.Poinc.Tors.AnyField GlobalTheory.Poinc.Tors.ValPair
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
variable {F : Type} [Field F] [Algebra (FractionRing R) F]

theorem GlobalTheory.Poinc.Tors.Translate.exists_act_value (N : ℕ) (θ : ThetaGrp A.A A.L (N : ℤ) (TFK (R := R) F)) (x₁ x₂ : TFK (R := R) F ⟶ A.A)
    (hx : x₂ = x₁ * θ.pt) (e₁ : FrAt x₁) (he₁ : e₁.IsGen) (e₂ : FrAt x₂) (he₂ : e₂.IsGen) :
    ∃ u : F, u ≠ 0 ∧ ∀ (t t' : SecA A F N) (c : F), IsActOf A.A A.L (N : ℤ) θ t t' → ValAt t x₂ e₂ c →
      ValAt t' x₁ e₁ (u * c) := by sorry
