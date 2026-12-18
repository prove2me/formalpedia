-- Prove2me | Theorems.hex_bf.hex_ed.Thm_GlobalTheory_FlagRankTwoStar_effDeg_add_eq
-- name    : GlobalTheory.FlagRankTwoStar.effDeg_add_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:47:44.764501+00:00
-- url     : https://prove2.me/theorems/bfed51d1-efe7-5670-847e-b28d2d78028f
-- title:
--   Flag Rank Two Star: eff Deg add eq
-- statement:
--   The Flag Rank Two Star construction uses the eff Deg add eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairDivisorCapDegVanish.lean#L141-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairDivisorCapDegVanish.lean#L141-L166

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_cb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeSymmetric
import Definitions.hex_f3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationFlagFiltrationExists
import Definitions.hex_45.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericMapExtendsAfterScaling
import Definitions.hex_e2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairDivisorClassSumStatement
import Definitions.hex_1e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairDivisorCapDegVanish
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_a9.hex_ff.Thm_GlobalTheory_FlagMod_resG_resG
import Theorems.hex_d2.hex_ed.Thm_GlobalTheory_KS_VertReg_resG_resG
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG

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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory GlobalTheory.FlagRankTwoStar
open GlobalTheory.Vert.Model
open GlobalTheory.VB (IsVB Chart det)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM)
open GlobalTheory.LB (resG_resG resG_self)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Z : Model O}

theorem GlobalTheory.FlagRankTwoStar.effDeg_add_eq {I₁ I₂ I₃ I₄ : Z.effVert} {e₁ e₂ e₃ e₄ t₁ t₂ t₃ t₄ : Pic Z.X}
    (h : ∀ x, bwdDiff e₁ (chiLenPic O (divMod I₁.1)) (t₁ + x) +
      bwdDiff e₂ (chiLenPic O (divMod I₂.1)) (t₂ + x) =
      bwdDiff e₃ (chiLenPic O (divMod I₃.1)) (t₃ + x) +
        bwdDiff e₄ (chiLenPic O (divMod I₄.1)) (t₄ + x)) (y : PicSym Z.X) :
    effDeg I₁ (firstChernPic e₁ * y) + effDeg I₂ (firstChernPic e₂ * y) =
      effDeg I₃ (firstChernPic e₃ * y) + effDeg I₄ (firstChernPic e₄ * y) := by sorry
