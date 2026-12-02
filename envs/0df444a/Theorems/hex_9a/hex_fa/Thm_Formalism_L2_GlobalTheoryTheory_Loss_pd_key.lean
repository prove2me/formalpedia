-- Prove2me | Theorems.hex_9a.hex_fa.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pd_key
-- name    : Formalism.L2.GlobalTheoryTheory.Loss.pd_key
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:54:25.516242+00:00
-- url     : https://prove2.me/theorems/9afa8c07-b870-5456-bc5a-55cd973caf4b
-- title:
--   Loss: pd key
-- statement:
--   The Loss construction uses the pd key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L1098-L1112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L1098-L1112

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_89.hex_24.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_n1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds Formalism.LFunctionChainParameters.LErr
variable {D : D7} {L : SizeData₂ D} {X : G.Inst D L} {K : G.Consts} {Cr C bo : ℝ} {P : Par}

theorem Formalism.L2.GlobalTheoryTheory.Loss.pd_key (c0 lt0 ltX : Prop) [Decidable c0] [Decidable lt0] [Decidable ltX] (hlt : lt0 → ltX)
    (CA1 MA1 CupProductTensor MA2 bo CB MB : ℝ) (h1 : CA1 ≤ MA1) (h2 : CupProductTensor ≤ MA2) (h3 : CB ≤ MB) (n1 : 0 ≤ MA1) (n2 : 0 ≤ MA2)
    (n3 : 0 ≤ MB) (nb : 0 ≤ bo) :
    (if c0 then (if lt0 then CA1 else if ltX then CupProductTensor + bo else 0) else 0) + (if c0 ∧ ltX then CB else 0) ≤
      (if ltX then (if lt0 then MA1 else MA2 + bo) + MB else 0) := by sorry
