-- Prove2me | Theorems.hex_6a.hex_e9.Thm_PositivityTheory_Xgn_A_s_blowupfibre_inertiaDeg_eq_relDeg
-- name    : PositivityTheory.Xgn.A_s_blowupfibre.inertiaDeg_eq_relDeg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:48:23.135828+00:00
-- url     : https://prove2.me/theorems/6ae9caa1-159f-5d14-b3cf-b6175b3f16a6
-- title:
--   A s blowupfibre: inertia Deg eq rel Deg
-- statement:
--   The A s blowupfibre construction uses the inertia Deg eq rel Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XSBlowupfibre.lean#L219-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XSBlowupfibre.lean#L219-L302

import Mathlib
import Definitions.hex_09.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreDegreeCut
import Definitions.hex_e5.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpFibreSemilocal
import Definitions.hex_21.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocCentreDom
import Definitions.hex_32.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocFamilyFinite
import Definitions.hex_31.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocFibreFinite
import Definitions.hex_c4.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocFibreMinimal
import Definitions.hex_56.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocFinite
import Definitions.hex_50.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocInChart
import Definitions.hex_b2.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocLocalization
import Definitions.hex_b6.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocMaxCentre
import Definitions.hex_6c.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocMax
import Definitions.hex_ba.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocMaxPoint
import Definitions.hex_ce.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocPointLoc
import Definitions.hex_7d.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocPointMax
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingFrac
import Definitions.hex_57.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingInj
import Definitions.hex_ac.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingIso
import Definitions.hex_39.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpColonFinite
import Definitions.hex_49.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingDimLe
import Definitions.hex_52.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingIsLocal
import Definitions.hex_15.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingLocal
import Definitions.hex_6d.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingMem
import Definitions.hex_88.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingNoetherian
import Definitions.hex_9b.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleHomLoc
import Definitions.hex_e1.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PChartsInColon
import Definitions.hex_ea.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPowSpanFinrankBounded
import Definitions.hex_fa.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPrincipalReductionOfBoundedGens
import Definitions.hex_1e.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMultiHomogPrimeAvoid
import Definitions.hex_c3.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialIdealCorresp
import Definitions.hex_c3.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PPFDegree
import Definitions.hex_3b.hex_b1.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSBlowupfibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_s_blowupfibre
open GroundTheory.Heights₂.Heights.NumbersDVR GroundTheory.Heights₂.Heights.FieldNumbers MvPolynomial
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

theorem PositivityTheory.Xgn.A_s_blowupfibre.inertiaDeg_eq_relDeg {O k K : Type} [CommRing O] [Field k] [Fintype K] [DecidableEq K]
    {ι : K → Type} {J : Type}
    (π : O →+* k) (hπ : Function.Surjective π) (P W : Ideal (MRing ι O)) [P.IsPrime]
    (hPW : P ≤ W) (u : J → MRing ι O) (W' : Ideal (MRing (extIdx ι J) O))
    (hbl : blowUpOf P u ≤ W') (hW' : W'.comap (liftForm (ι := ι) (J := J) (R := O)) = W)
    (V' : Ideal (MRing (extIdx ι J) k)) [V'.IsPrime]
    (hV' : ∀ f : MRing (extIdx ι J) O, MvPolynomial.map π f ∈ V' ↔ f ∈ W')
    (h : blowUpOverLoc P W u ≤ blowUpLocRing P u W') (𝔫 : Ideal (blowUpOverLoc P W u))
    (h𝔫 : 𝔫.IsMaximal)
    (hloc : letI := (Subring.inclusion h).toAlgebra
      haveI := h𝔫.isPrime
      IsLocalization.AtPrime (blowUpLocRing P u W') 𝔫) :
    𝔫.inertiaDeg (homLocRing P W) = relDeg Function.Embedding.some V' := by sorry
