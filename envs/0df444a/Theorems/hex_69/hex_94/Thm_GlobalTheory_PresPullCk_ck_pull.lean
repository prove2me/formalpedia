-- Prove2me | Theorems.hex_69.hex_94.Thm_GlobalTheory_PresPullCk_ck_pull
-- name    : GlobalTheory.PresPullCk.ck_pull
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:12:53.795484+00:00
-- url     : https://prove2.me/theorems/6994673f-e8a4-55fc-a709-bbbc4cc40b44
-- title:
--   Pres Pull Ck: ck pull
-- statement:
--   The Pres Pull Ck construction uses the ck pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernClassPullbackFibreDegree.lean#L29-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernClassPullbackFibreDegree.lean#L29-L69

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_5e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfHomPull
import Definitions.hex_80.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkUniqueCharacterizationStatement
import Definitions.hex_b8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelTrivializingBlowupStatement
import Definitions.hex_20.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeFinitePullbackStatement
import Definitions.hex_6f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreDegreeMultiplicativeStatement
import Definitions.hex_55.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairPullbackCompositeStatement
import Definitions.hex_6d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassPullbackFibreDegree
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_f3.hex_d3.Thm_GlobalTheory_CkPairWd_ck_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_cb.hex_e4.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_ck

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PresPullCk
open GlobalTheory.Vert.Model

theorem GlobalTheory.PresPullCk.ck_pull : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime]
    [CharZero O] [CharP (ResidueField O) p] (B B' : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X →
    GlobalTheory.IsNormalScheme B'.X → ∀ (f : GlobalTheory.Vert.Model.Hom B' B), f.relDim = 0 → ∀ (P : Pres B) (k : ℕ)
    (Q : PicSym B.X), (P.pull f).ck p k (picSymPull f.f Q) = f.fibreDeg 1 * P.ck p k Q := by sorry
