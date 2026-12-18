-- Prove2me | Theorems.hex_53.hex_96.Thm_GlobalTheory_GSep_TermsUniq_valAt_congr
-- name    : GlobalTheory.GSep.TermsUniq.valAt_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:22:29.973496+00:00
-- url     : https://prove2.me/theorems/5396fcff-6719-5368-9c29-a818b19aba88
-- title:
--   Terms Uniq: val At congr
-- statement:
--   The Terms Uniq construction uses the val At congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMemberTermsCoefficientsUnique.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMemberTermsCoefficientsUnique.lean#L54-L62

import Mathlib
import Definitions.hex_24.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistAtEach
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_bf.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumFCompEquiv
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TxFrameTranslate
import Definitions.hex_30.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrExp
import Definitions.hex_61.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_YKThNeZero
import Definitions.hex_39.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaConstantNeZeroUniformisedMember
import Definitions.hex_2f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionEqOfValuesAtLabelTorsionStatement
import Definitions.hex_bd.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationGenericFramesScaleByConstantStatement
import Definitions.hex_cd.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberExpansionTermsEqStatement
import Definitions.hex_4b.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberTorsionPointsEqSameValuesStatement
import Definitions.hex_57.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberTorsionFrameUniqueStatement
import Definitions.hex_d2.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberTermsCoefficientsUnique
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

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
open GlobalTheory.UT.CoefBasic
noncomputable section
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.TermsUniq
variable {R : Type} [CommRing R] [IsDomain R] {F : Type} [Field F] [Algebra (FractionRing R) F]

theorem GlobalTheory.GSep.TermsUniq.valAt_congr {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {k : ℕ} {th : SecA A F k}
    {x : TFK (R := R) F ⟶ A.A} {e e' : FrAt x} {c : F} (h : ValAt th x e c)
    (he : ∀ z J, Good A.L z J → val e' (𝟙 _) z J = val e (𝟙 _) z J) : ValAt th x e' c := by sorry
