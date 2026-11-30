-- Prove2me | Theorems.hex_b1.hex_40.Thm_PositivityTheory_PfBern_ThmA_colMat_mulVec
-- name    : PositivityTheory.PfBern.ThmA.colMat_mulVec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:40:14.645699+00:00
-- url     : https://prove2.me/theorems/b14026e3-a5d9-5068-b368-d17cb940c7ef
-- title:
--   Thm A: col Mat mul Vec
-- statement:
--   The Thm A construction uses the col Mat mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/TheoremAFromLeviTranspose/TheoremAOfLeviTranspose.lean#L50-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/TheoremAFromLeviTranspose/TheoremAOfLeviTranspose.lean#L50-L58

import Mathlib
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
import Definitions.hex_d2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TransposeInvariantOfConjInvariantDistributionGL
import Definitions.hex_0c.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_TheoremAFromLeviTranspose_TheoremAOfLeviTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.GelfandKazhdan
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.ThmA
variable (k : Type) [Field k]
variable {k}

theorem PositivityTheory.PfBern.ThmA.colMat_mulVec {n : ℕ} (c : Fin n → k) (r : Fin (n + 1) → k) :
    colMat k n c *ᵥ r = r (Fin.last n) • colVec c := by sorry
