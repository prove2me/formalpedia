-- Prove2me | Theorems.hex_b7.hex_3b.Thm_GlobalTheory_PolKer_polMatch_zero_thetaSub
-- name    : GlobalTheory.PolKer.polMatch_zero_thetaSub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:17:22.595722+00:00
-- url     : https://prove2.me/theorems/b73bf673-9daf-56a1-9663-95eecbfa7a54
-- title:
--   Pol Ker: pol Match zero theta Sub
-- statement:
--   The Pol Ker construction uses the pol Match zero theta Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MatchedMapsTripleFactor.lean#L22-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MatchedMapsTripleFactor.lean#L22-L62

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_85.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubSelf
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ff.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolMatchLinear
import Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumPureMemAlgD
import Definitions.hex_95.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePlaceUnitaryPointKeepsZeroMatchedDataStatement
import Definitions.hex_61.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsOrbitSumStatement
import Definitions.hex_18.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsKernelEqStatement
import Definitions.hex_fb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AlgebraicDataUnitaryRelationsFinitePlacePolZeroStatement
import Definitions.hex_38.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsKernelSumStatement
import Definitions.hex_53.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsKernelIntegralStatement
import Definitions.hex_79.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAlgebraicDatumNotMatchedZeroStatement
import Definitions.hex_db.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolynomialMatchZeroIffPureTensorImageZeroStatement
import Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsTripleFactor
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct

theorem GlobalTheory.PolKer.polMatch_zero_thetaSub : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (Bs : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (Xc : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E)
    (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsTriple Bs G Xc om om' →
    ∀ (R : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.RealMaps F a a') (Rf : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.FinMaps F a a'),
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsMatched Bs G Xc om om' R Rf →
    ∃ K, GlobalTheory.CoinvKer.IsThetaSub om Bs.emb (GlobalTheory.SquareAgree.algD G.M Bs.ψ Bs.emb) K ∧
      K ≠ GlobalTheory.SquareAgree.algD G.M Bs.ψ Bs.emb ∧
      ∀ ΦD ∈ GlobalTheory.SquareAgree.algD G.M Bs.ψ Bs.emb, (ΦD ∈ K ↔ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.PolMatch Bs G Xc R Rf ΦD 0) := by sorry
