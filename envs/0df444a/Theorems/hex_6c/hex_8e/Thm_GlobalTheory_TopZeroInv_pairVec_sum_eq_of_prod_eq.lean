-- Prove2me | Theorems.hex_6c.hex_8e.Thm_GlobalTheory_TopZeroInv_pairVec_sum_eq_of_prod_eq
-- name    : GlobalTheory.TopZeroInv.pairVec_sum_eq_of_prod_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:11:25.638492+00:00
-- url     : https://prove2.me/theorems/6c8eb536-3eb4-551f-bf5a-02def567058d
-- title:
--   Top Zero Inv: pair Vec sum eq of prod eq
-- statement:
--   The Top Zero Inv construction uses the pair Vec sum eq of prod eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairVecSumEqOfProdEq.lean#L176-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairVecSumEqOfProdEq.lean#L176-L203

import Mathlib
import Definitions.hex_a1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsEq
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialisedUniversalSeriesEqTwistedThetaSeries
import Definitions.hex_05.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultilinearSumEqOfProdFunEqStatement
import Definitions.hex_35.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedKernelOfVectorAddStatement
import Definitions.hex_ea.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedKernelOfVectorSmulStatement
import Definitions.hex_93.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearMapChainCompositeUpdateAddStatement
import Definitions.hex_3e.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearMapChainCompositeUpdateSmulStatement
import Definitions.hex_c9.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairVecSumEqOfProdEq
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.TopZeroInv
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.TopZeroInv

theorem GlobalTheory.TopZeroInv.pairVec_sum_eq_of_prod_eq : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
    (S : GridChoice W U) {t : T} {κ : Type} (a : κ →₀ ℂ) (f g : κ → Vecs G t)
    (x : ∀ j, FinPt G (.top j)) (y : ∀ i, FinPt G (.grid i D.R.m)) (v : VV ℂ (wt G (.top 0)))
    (w : VV ℂ (listedWt G (.grid 0 D.R.m))),
    (∀ c ∈ a.support, ∀ l, IsThetaFunO W.ψ _ _ (f c l)) → (∀ c ∈ a.support, ∀ l, IsThetaFunO W.ψ _ _ (g c l)) →
    (∀ z : ∀ l : Arr D, WO (G.pS (arrP t l)) (G.pT (arrP t l)),
      (a.sum fun c b => b * ∏ l, f c l (z l)) = a.sum fun c b => b * ∏ l, g c l (z l)) →
    (a.sum fun c b => b * pairVec S x y (f c) v w) = a.sum fun c b => b * pairVec S x y (g c) v w := by sorry
