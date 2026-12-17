-- Prove2me | Theorems.hex_ab.hex_e8.Thm_GlobalTheory_Poinc_IntTerm_term_eq_const_psi_theta
-- name    : GlobalTheory.Poinc.IntTerm.term_eq_const_psi_theta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:48:34.771426+00:00
-- url     : https://prove2.me/theorems/abe8947d-e1f1-57c2-a5e5-7cf9f3552ec5
-- title:
--   Int Term: term eq const psi theta
-- statement:
--   The Int Term construction uses the term eq const psi theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeOneTermEqConstMulPsiMulTheta.lean#L20-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeOneTermEqConstMulPsiMulTheta.lean#L20-L43

import Mathlib
import Definitions.hex_aa.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTheta
import Definitions.hex_0c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiZeroMulRigidificationConstantNeZeroStatement
import Definitions.hex_5a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeOneFamilyTermEqPsiThetaValueCharacterStatement
import Definitions.hex_73.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralGeneratorOfPsiCoordinateStatement
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseElementThetaTermIntegralPointStatement
import Definitions.hex_a8.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOfIsUnitConstantClosedPointLocalRingStatement
import Definitions.hex_88.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeOneTermEqConstMulPsiMulTheta
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.IntTerm

theorem GlobalTheory.Poinc.IntTerm.term_eq_const_psi_theta : ∀ (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V] (D : DegPre V) (θ : D.SecB 1 0), IntTerm.IsTheta D θ → ∀ s : Fam D (FractionRing V) 1, ∃ κ : FractionRing V, ∀ (g : GtPt D (𝟙_ (Over (Sp V)))) (g' : GtPtF D (FractionRing V)) (w : Frm D (FractionRing V) 1 g'.b) (l : FractionRing V), GtPt.IsPullF (FractionRing V) (toUnit (TF (R := V) (FractionRing V))).left g g' → w.IsGen → IntTerm.IntFrm D g.b w l → ∀ (mu : D.X) (r : V), Formalism.L2.Pj.PsiCoord D mu r → ∃ a : V, l * coef s g' w mu = κ * algebraMap V (FractionRing V) (r * a) ∧ (IntTerm.UnitAt D θ (D.c mu * g.b) → IsUnit a) := by sorry
