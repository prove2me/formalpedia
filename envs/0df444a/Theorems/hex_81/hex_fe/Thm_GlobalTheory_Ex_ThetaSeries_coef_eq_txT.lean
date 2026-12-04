-- Prove2me | Theorems.hex_81.hex_fe.Thm_GlobalTheory_Ex_ThetaSeries_coef_eq_txT
-- name    : GlobalTheory.Ex.ThetaSeries.coef_eq_txT
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:05:21.116255+00:00
-- url     : https://prove2.me/theorems/81fec634-c4cf-50e7-bd28-3ff0bf66fe2b
-- title:
--   Theta Series: coef eq tx T
-- statement:
--   The Theta Series construction uses the coef eq tx T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaConstantsEqDegenerationSeries.lean#L241-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaConstantsEqDegenerationSeries.lean#L241-L260

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_de.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantEqSumThetaTermsOddMultiple
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_0a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormalisingFactorStatement
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantsEqDegenerationSeries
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
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.ThetaSeries
open GlobalTheory.UT GlobalTheory.UT.SymFrame ReciprocityTheory.ChartRestriction.G.DVR
open CoefBasic
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N : NumD F} (ν : NumOf D F N) (y : (TF (R := R) F).left)

theorem GlobalTheory.Ex.ThetaSeries.coef_eq_txT [IsNoetherianRing R] (hL : Laws) {m : ℕ} (hm : Odd m) {p : QkPt D F (m ^ 2)} {q : N.QT (m ^ 2)}
    (hq : ν.QPt p q) {w} (hw : TXFrame (m ^ 2) p w) {g' : GtPtF D F} (hg' : ν.Pt g' (q.1.2 ^ m))
    {κ : LB.Gen (kapLB D (𝟙 D.P.A ^ m) (m ^ 2) 1)} (hκ : Normd κ) {w' : Frm D F 1 g'.b} (hw' : w'.IsGen)
    (hv : ∀ z J, Good D.P.L z J → val w (𝟙 _) z J * val κ p.g.b.left z J = val w' (𝟙 _) z J)
    {ϑ : Fam D F 1} {c : F} (hϑ : ν.FamV ϑ (c • N.vth)) (α : N.X) : coef ϑ g' w' (ν.eX α) = c * N.txT m q α := by sorry
