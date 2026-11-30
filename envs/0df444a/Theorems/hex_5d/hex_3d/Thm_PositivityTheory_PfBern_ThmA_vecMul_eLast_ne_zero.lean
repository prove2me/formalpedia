-- Prove2me | Theorems.hex_5d.hex_3d.Thm_PositivityTheory_PfBern_ThmA_vecMul_eLast_ne_zero
-- name    : PositivityTheory.PfBern.ThmA.vecMul_eLast_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:41:14.390271+00:00
-- url     : https://prove2.me/theorems/5d3d877d-dd1b-5b3f-932c-08f993a992d6
-- title:
--   Thm A: vec Mul e Last ne zero
-- statement:
--   The Thm A construction uses the vec Mul e Last ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/TheoremAFromLeviTranspose/TheoremAOfLeviTranspose.lean#L71-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/TheoremAFromLeviTranspose/TheoremAOfLeviTranspose.lean#L71-L79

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

theorem PositivityTheory.PfBern.ThmA.vecMul_eLast_ne_zero {n : ℕ} (g : GL (Fin (n + 1)) k) :
    vecMul (eLast k n) (g : Matrix (Fin (n + 1)) (Fin (n + 1)) k) ≠ 0 := by sorry
