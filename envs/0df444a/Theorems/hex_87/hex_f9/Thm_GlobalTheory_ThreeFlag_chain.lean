-- Prove2me | Theorems.hex_87.hex_f9.Thm_GlobalTheory_ThreeFlag_chain
-- name    : GlobalTheory.ThreeFlag.chain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:42:48.132544+00:00
-- url     : https://prove2.me/theorems/87f9579b-2bee-5e00-85e1-a6dfe98a1a9c
-- title:
--   Three Flag: chain
-- statement:
--   The Three Flag construction uses the chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIsoNormalModel.lean#L55-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIsoNormalModel.lean#L55-L81

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsosSubbundleModificationStatement
import Definitions.hex_da.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairCompositionExistsStatement
import Definitions.hex_82.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleGenericIsoCompatibleStatement
import Definitions.hex_0d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoNormalModel
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_85.hex_7f.Thm_GlobalTheory_Adelic_LinSys_comp_str
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_be.hex_83.Thm_GlobalTheory_CanonGaugeAssembly_Cob_chain
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_fb.hex_16.Thm_GlobalTheory_SS_Dil_chain
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_75.hex_4e.Thm_GlobalTheory_ZM_Amp_comp_str
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_90.hex_cd.Thm_ReciprocityTheory_L2DbarEstimates_chain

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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory.VB (IsVB IsSubbundle)
open GlobalTheory GlobalTheory.ThreeFlag
open GlobalTheory.Vert GlobalTheory.Vert.Model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.ThreeFlag.chain (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] :
    ∀ (r : ℕ) (B : Model O), IsNormalScheme B.X → ∀ (E E' E'' : B.X.Modules)
    (φ : B.GenIso E E') (φ' : B.GenIso E' E''), IsVB E r → IsVB E' r → IsVB E'' r →
    ∃ (B' : Model O) (f : Hom B' B), IsNormalScheme B'.X ∧ f.relDim = 0 ∧
      ∃ (P : FlagPair (φ.pull f.comp_str) r) (P' : FlagPair (φ'.pull f.comp_str) r), P'.fl = P.fl' := by sorry
