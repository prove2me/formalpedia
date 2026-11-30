-- Prove2me | Theorems.hex_7b.hex_01.Thm_Formalism_LFunctionChainParameters_LChain2_latticeCollapse
-- name    : Formalism.LFunctionChainParameters.LChain2.latticeCollapse
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T03:13:49.778571+00:00
-- url     : https://prove2.me/theorems/7b016a2e-1aab-4e6c-b88f-61b807541abf
-- title:
--   LChain2: lattice Collapse
-- statement:
--   The LChain2 construction uses the lattice Collapse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/ChainLatticeSizesModelEventually.lean#L1949-L2103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/ChainLatticeSizesModelEventually.lean#L1949-L2103

import Definitions.hex_f9.hex_bc.Def_Formalism_SizeWindowBrackets_Chain2aCoreNoAnalytic
import Definitions.hex_6e.hex_a6.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PChain
import Definitions.hex_2e.hex_29.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SlopeInequalityOfLattices
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_74.hex_45.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AdmissibleSchurLemma
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
import Definitions.hex_3c.hex_be.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ProjectiveLines
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_18.hex_f8.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HtGram
import Definitions.hex_13.hex_a3.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PolygonSlopeSum
import Definitions.hex_95.hex_65.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SizeMu
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Matrix
open Formalism.HN
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LChain2
open Formalism Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
open Formalism.LFunctionChainParameters.ProjectiveLineModels (stdLat inclMat)

theorem Formalism.LFunctionChainParameters.LChain2.latticeCollapse (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (v0 : InfinitePlace K)
    (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H] (D : ArithData H) (ell : AddChar (E0 × H) ℂ → ℂ) (N : ℕ)
    (TT T2 : Finset H) (m : ℕ) (a : H → ℝ) (w : H → Fin m → E0 × H → ℝ) (G : Glob) (C : Consts) (cT hs : ℝ)
    (T : H → ℕ)
    (hx : 1 ≤ G.x) (hε : 0 < G.ε) (hk : 1 ≤ G.k) (hLa : 0 ≤ G.La) (hv : 0 < G.v) (hm : 1 ≤ m)
    (hsg20 : G.x ^ (-C.cHH) ≤ 1 / 20)
    (hC : 4 ≤ C.cSl1 ∧ 4 * cT ≤ C.cSl1 ∧ 0 ≤ cT ∧ 0 ≤ C.cE ∧ 0 ≤ C.cH ∧ 0 ≤ C.cCount ∧ 0 ≤ C.cSlope ∧ 0 ≤ C.cLoss)
    (hbar : 1 / 4 ≤ G.delBar ∧ 6 * G.x ^ (-C.cHH) ≤ G.etaBar ∧ 0 ≤ G.eBar ∧ G.eBar ≤ 1 / 4)
    (hTp : ∀ u0, (T u0).Prime) (hT4 : ∀ u0, 4 * (PhiSet (H := H)).card ≤ T u0)
    (hT18 : ∀ u0, 18 * ((PhiSet (H := H)).card : ℝ) / (G.x ^ (-C.cHH)) ^ 2 ≤ (T u0 : ℝ))
    (hsmall : ∀ u0, 4 * ((PhiSet (H := H)).card : ℝ) / (T u0 : ℝ) * bTx G.x G.ε ^ 2
      + dT (PhiSet (H := H)).card (T u0) ≤ 1)
    (hCl : ∀ u0, (∑ j : Fin m, (1 / ((PhiSet (H := H)).card : ℝ)) * ∑ ρ : Fin (PhiSet (H := H)).card,
        Real.log (w u0 j (ePhi ρ) * G.v / Real.pi)) + (m : ℝ) * G.lg
        - C.cCount * (G.La + (m : ℝ) ^ 2 * G.La / G.k) ≤ Real.log (T u0 : ℝ))
    (hCu : ∀ u0, Real.log (T u0 : ℝ) ≤ C.cCount * (m : ℝ) * Real.log (bTx G.x G.ε))
    (hs0 : 0 ≤ hs)
    (hmin : ∀ u0, -hs ≤ muMinDef (Pi.basisFun K (Fin ((T u0 - 2) ^ (PhiSet (H := H)).card))) (fun _ => 1)
      (ProjectiveLineModels.stdLat K _))
    (hmax : ∀ u0, muMaxDef (Pi.basisFun K (Fin ((T u0 - 2) ^ (PhiSet (H := H)).card)
        ⊕ Fin ((T u0 - 1) ^ (PhiSet (H := H)).card - (T u0 - 2) ^ (PhiSet (H := H)).card))) (fun _ => 1)
      (ProjectiveLineModels.stdLat K _) ≤ C.cSlope * (Fintype.card TT : ℝ) * aTx G.x G.ε * G.La)
    (hTop : ∀ u0, hs + ∑ t ∈ TT, ∑ j : Fin m, ASK D N (a t) t (w u0 j) ≤
      (∑ t : TT, ((m : ℝ) * (ph (a t) - a t * (Real.eulerMascheroniConstant + Real.log (Real.pi / G.v) - (ell chC).re))
          - a t * Real.log (T u0 : ℝ)))
        + (m : ℝ) * (∑ t : TT, a t) * G.lg
        + C.cDiv * (Fintype.card TT : ℝ) * aTx G.x G.ε * G.La
        + C.cDiv * (m : ℝ) * ((2 * (Fintype.card H : ℝ)) * m * bTx G.x G.ε * G.x ^ G.ε
            + (T2.card : ℝ) * G.k * bTx G.x G.ε * G.x ^ G.ε
              / ((Fintype.card H : ℝ) * ((Fintype.card H : ℝ) * G.x ^ (-G.ε))))
          * G.x ^ (C.eDiv * G.ε)) :
    ∃ (Mw : ℕ) (Fm : H → Fam (Fin Mw) m), 0 < Mw ∧ (Mw : ℝ) < G.x ^ C.cHH + 1 ∧ (∀ u0 u, (Fm u0).T u = T u0) ∧
      InputsL D ell G C cT N TT T2 a w Fm ∧ LossBounds (mkData G C.cHH D ell N TT T2 a w Fm) C := by sorry
