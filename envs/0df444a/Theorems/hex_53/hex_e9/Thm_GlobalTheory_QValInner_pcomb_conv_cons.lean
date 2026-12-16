-- Prove2me | Theorems.hex_53.hex_e9.Thm_GlobalTheory_QValInner_pcomb_conv_cons
-- name    : GlobalTheory.QValInner.pcomb_conv_cons
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:44:15.894673+00:00
-- url     : https://prove2.me/theorems/53e9632b-8501-56d0-b37a-2eea6bc94ce4
-- title:
--   QVal Inner: pcomb conv cons
-- statement:
--   The QVal Inner construction uses the pcomb conv cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IteratedInnerIntegralAtFirstOfSplitPlaces.lean#L44-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IteratedInnerIntegralAtFirstOfSplitPlaces.lean#L44-L59

import Mathlib
import Definitions.hex_f5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValQOfValQr
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDoubleStepLocalIteratedIntegralProofStatement
import Definitions.hex_cb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalInvariantIntegralsSymmetricHaarSubgroupsStatement
import Definitions.hex_f4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupClosedEmbeddingIntegralStatement
import Definitions.hex_c4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalSchrodingerModelUniqTransportExistsStatement
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_a0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombAwayFromPlaceKeepsVacuumStatement
import Definitions.hex_18.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OtherPlacesConvolutionFiniteAwayOrthogonalStatement
import Definitions.hex_59.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedInnerIntegralAtFirstOfSplitPlaces
import Theorems.hex_43.hex_7e.Thm_Formalism_FourierDecayAlt_P_FiniteSumLocalExpansion_conv
import Theorems.hex_64.hex_72.Thm_Formalism_FourierDecayAlt_P_Jx1_conv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_94.hex_da.Thm_GlobalTheory_SeeSaw_PerSumProof_conv
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.QVal GlobalTheory.FinPl
noncomputable section
open GlobalTheory GlobalTheory.QValInner
variable {D : D7}

theorem GlobalTheory.QValInner.pcomb_conv_cons {G : Type} [Monoid G] (e : G →₀ ℂ) (l : List (G →₀ ℂ)) (F : G → ℂ) :
    GlobalTheory.PosOne.comb (conv (e :: l)) F =
      GlobalTheory.PosOne.comb (conv l) (fun b => GlobalTheory.PosOne.comb e (fun a => F (a * b))) := by sorry
