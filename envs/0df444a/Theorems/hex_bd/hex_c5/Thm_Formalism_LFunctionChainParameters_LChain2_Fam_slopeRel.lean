-- Prove2me | Theorems.hex_bd.hex_c5.Thm_Formalism_LFunctionChainParameters_LChain2_Fam_slopeRel
-- name    : Formalism.LFunctionChainParameters.LChain2.Fam.slopeRel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T01:43:12.120874+00:00
-- url     : https://prove2.me/theorems/bdc5b85e-e419-41da-bb70-1fa6c291b886
-- title:
--   Fam: slope Rel
-- statement:
--   The Fam construction uses the slope Rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/ChainLatticeSizesModelEventually.lean#L134-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/ChainLatticeSizesModelEventually.lean#L134-L170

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
open Formalism.LFunctionChainParameters.LChain2.Fam
variable {I : Type} {m : ℕ} (F : Fam I m)

theorem Formalism.LFunctionChainParameters.LChain2.Fam.slopeRel (u : I) (f : ℕ) (bb : ℝ) (hX : ∀ v, IsUnit (F.X u v).det) (hd : 0 < F.du u)
    (hP : F.PlaceHyp f bb) :
    muMaxDef (F.b u) (F.X u) (F.N' u) ≤
      muMaxDef (F.b u) (F.X u) (F.M u) + UnitWeightPartition.Sg F.S lE (F.sgR u) F.tauR ∧
    muDef (F.b u) (F.X u) (F.N' u) =
      muDef (F.b u) (F.X u) (F.M u) + UnitWeightPartition.Sg F.S lE (F.sgR u) F.tauR
        - UnitWeightPartition.BeSum F.S lE (F.du u) (F.lenR u) F.tauR := by sorry
