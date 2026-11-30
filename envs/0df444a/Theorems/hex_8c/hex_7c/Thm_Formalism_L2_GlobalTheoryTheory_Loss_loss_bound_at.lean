-- Prove2me | Theorems.hex_8c.hex_7c.Thm_Formalism_L2_GlobalTheoryTheory_Loss_loss_bound_at
-- name    : Formalism.L2.GlobalTheoryTheory.Loss.loss_bound_at
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:26:05.19342+00:00
-- url     : https://prove2.me/theorems/8c7c6fc7-f30a-587d-b9cf-11e845da45f8
-- title:
--   Loss: loss bound at
-- statement:
--   The Loss construction uses the loss bound at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L766-L816
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L766-L816

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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

theorem Formalism.L2.GlobalTheoryTheory.Loss.loss_bound_at (H : PtH X K Cr) (hT : ∀ u, ¬ InertK D (D.mem u).A.T)
    (hask : ∀ j ∈ SizeData₂.lifts D, ∀ (t : D.host.TT) (p : ℕ), p.Prime → InertK D p →
      askAt ((ldAt X K C bo).Iex j t.1.val p) ((ldAt X K C bo).at_ t.1.val) p ((ldAt X K C bo).wz j t.1.val p) = L.vonMangoldtClassSum j t p)
    (hG : LinkG_at X K C bo) (p : ℕ) (hp : p ∈ PsAt L) (h : clAt X K p = PClass.served) :
    Formalism.LFunctionChainParameters.DeficitSplitLemmas.SizeData₂ (SizeData₂.lifts D) (TTv D) (ldAt X K C bo).TTp
      (fun j t p => askAt ((ldAt X K C bo).Iex j t p) ((ldAt X K C bo).at_ t) p ((ldAt X K C bo).wz j t p))
      (ldAt X K C bo).gain (ldAt X K C bo).tau (ldAt X K C bo).lo (ldAt X K C bo).fl p := by sorry
