-- Prove2me | Theorems.hex_c0.hex_83.Thm_Formalism_LFunctionChainParameters_LChain2_ev_levelW
-- name    : Formalism.LFunctionChainParameters.LChain2.ev_levelW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T01:42:35.196748+00:00
-- url     : https://prove2.me/theorems/c083db10-50dc-5068-b82a-2c2721b840c8
-- title:
--   LChain2: ev level W
-- statement:
--   The LChain2 construction uses the ev level W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/ChainLatticeSizesModelEventually.lean#L2400-L2462
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/ChainLatticeSizesModelEventually.lean#L2400-L2462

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
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

theorem Formalism.LFunctionChainParameters.LChain2.ev_levelW (x ε lg : ℝ) (m T : ℕ) (TT T2 : Finset H) (h48 : 48 ≤ x) (hm1 : 1 ≤ m)
    (hLa : 0 ≤ Real.log (aTx x ε) + x ^ (ε / 3)) (hk0 : 0 < ModelText.kTx x ε)
    (hN : NodeSizes T2 (bTx x ε) (bpTx x ε) (ModelText.etaTx x ε) (ModelText.wF x ε m TT T2))
    (heta : ModelText.etaTx x ε + 1 ≤ bTx x ε) (hbpb : bpTx x ε ≤ bTx x ε)
    (hTp : T.Prime) (hT4 : 4 * (PhiSet (H := H)).card ≤ T)
    (hT18 : 18 * ((PhiSet (H := H)).card : ℝ) * x ^ 2 ≤ (T : ℝ))
    (hTlev : 4 * ((PhiSet (H := H)).card : ℝ) / (T : ℝ) * bTx x ε ^ 2
      + ((PhiSet (H := H)).card : ℝ) * Real.log ((T : ℝ) - 1) / ((T : ℝ) - 2) ≤ 1)
    (hlogT : Real.log (T : ℝ) ≤ 4 * x ^ ε)
    (hmlg : (m : ℝ) * lg = Real.log (T : ℝ) - (m : ℝ) * (Real.log 2 + x ^ ε)) :
    LevelWindow (evG x ε lg) evC (ModelText.wF x ε m TT T2) (fun _ => T) := by sorry
