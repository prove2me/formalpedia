-- Prove2me | Theorems.hex_ce.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pf_card_Wt
-- name    : Formalism.L2.GlobalTheoryTheory.Loss.pf_card_Wt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:28:04.228689+00:00
-- url     : https://prove2.me/theorems/cebb3408-f8fc-53ff-b85e-a73d7fe1c203
-- title:
--   Loss: pf card Wt
-- statement:
--   The Loss construction uses the pf card Wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L1936-L1941
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L1936-L1941

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_15.hex_76.Thm_Formalism_MainNotions_Lnk_winA
import Theorems.hex_2c.hex_0e.Thm_Formalism_MainNotions_Lnk_winB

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
open Formalism.BasicNotions Formalism.MainNotions
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ} {i0 : Fm.Ix x}

theorem Formalism.L2.GlobalTheoryTheory.Loss.pf_card_Wt (hx : Fm.x1 < x) :
    (Fintype.card (Lnk.Wt Fm x i0) : ℝ) =
      ((G.box (Fm.D x i0) (G.winA (Fm.D x i0) (Fm.L x i0).sc)).card : ℝ) *
        ((G.box (Fm.D x i0) (G.winB (Fm.D x i0) Fm.GK (Fm.L x i0).sc)).card : ℝ) := by sorry
