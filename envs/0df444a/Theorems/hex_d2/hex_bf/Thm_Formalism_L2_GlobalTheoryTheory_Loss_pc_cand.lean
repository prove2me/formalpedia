-- Prove2me | Theorems.hex_d2.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pc_cand
-- name    : Formalism.L2.GlobalTheoryTheory.Loss.pc_cand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:54:10.459841+00:00
-- url     : https://prove2.me/theorems/d2bfe68c-ae3d-5cea-9010-5bc97d850ba7
-- title:
--   Loss: pc cand
-- statement:
--   The Loss construction uses the pc cand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L700-L720
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L700-L720

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)
variable {X K Cr}
variable (X K Cr)

theorem Formalism.L2.GlobalTheoryTheory.Loss.pc_cand (hK : K.Nonneg) (hCr : 1 ≤ Cr) (p : ℕ) (hpp : p.Prime) (hc0 : G.IsResidueClassZero D p) (hpX : (p : ℝ) < L.sc.X')
    (h : ¬ NoGain X K Cr p) :
    G.Cand D L K p ∧ G.Sig X K (G.aL L) (G.bL L) p ≤ L.sc.x ^ (-L.sc.eps) := by sorry
