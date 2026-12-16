-- Prove2me | Theorems.hex_6b.hex_88.Thm_GlobalTheory_PolDeg_QuadIff_even_at
-- name    : GlobalTheory.PolDeg.QuadIff.even_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:07:30.448363+00:00
-- url     : https://prove2.me/theorems/6b88d10b-b1a4-5478-86a9-cddcdc013b47
-- title:
--   Quad Iff: even at
-- statement:
--   The Quad Iff construction uses the even at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RescalePsiEvenTauBimultIff.lean#L84-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RescalePsiEvenTauBimultIff.lean#L84-L89

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
import Definitions.hex_f1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RescalePsiEvenTauBimultIff
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym
import Theorems.hex_74.hex_97.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_rescale
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolDeg GlobalTheory.PolDeg.QuadIff
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.PolDeg.QuadIff.even_at (D : DegPre R) (g : D.X → (FractionRing R)ˣ) (h : D.PsiEven) (χ : D.X) {z : (TK R).left} {J}
    (hJ : Good D.P.L z J) :
    val ((rescale D g).psi (-χ : D.X)) (𝟙 _) z J * val (LB.pullGen D.P.L _ _ D.sym (D.xK χ)) (𝟙 _) z J =
      val ((rescale D g).psi χ) (𝟙 _) z J ↔ g (-χ) = g χ := by sorry
