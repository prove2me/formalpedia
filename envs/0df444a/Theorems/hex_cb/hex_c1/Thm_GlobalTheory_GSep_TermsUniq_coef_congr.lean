-- Prove2me | Theorems.hex_cb.hex_c1.Thm_GlobalTheory_GSep_TermsUniq_coef_congr
-- name    : GlobalTheory.GSep.TermsUniq.coef_congr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T02:28:04.286262+00:00
-- url     : https://prove2.me/theorems/cbc195a5-594d-53dd-a4d5-6f8e1c314d80
-- title:
--   Terms Uniq: coef congr
-- statement:
--   The Terms Uniq construction uses the coef congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMemberTermsCoefficientsUnique.lean#L66-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMemberTermsCoefficientsUnique.lean#L66-L74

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
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_5c.hex_2b.Thm_GlobalTheory_UT_ThetaSum_coef_congr
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
variable {D : DegPre R}

theorem GlobalTheory.GSep.TermsUniq.coef_congr {k : ℕ} {g g₂ : GtPtF D F} {w : Frm D F k g.b} {w₂ : Frm D F k g₂.b} (hw : w.IsGen)
    (hb : g₂.b = g.b) (hs : ∀ χ z J, Good D.P.L z J → val (g₂.s χ) (𝟙 _) z J = val (g.s χ) (𝟙 _) z J)
    (hv : ∀ z J, Good D.P.L z J → val w₂ (𝟙 _) z J = val w (𝟙 _) z J) (s : Fam D F k) (χ : D.X) :
    coef s g₂ w₂ χ = coef s g w χ := by sorry
