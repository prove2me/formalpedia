-- Prove2me | Theorems.hex_72.hex_d6.Thm_PositivityTheory_PfBern_ThmA_vecMul_trGL_unip
-- name    : PositivityTheory.PfBern.ThmA.vecMul_trGL_unip
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:41:12.842127+00:00
-- url     : https://prove2.me/theorems/72d6d7b7-dffc-5586-84e8-b5ec533aa34b
-- title:
--   Thm A: vec Mul tr GL unip
-- statement:
--   The Thm A construction uses the vec Mul tr GL unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/TheoremAFromLeviTranspose/TheoremAOfLeviTranspose.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/TheoremAFromLeviTranspose/TheoremAOfLeviTranspose.lean#L65-L69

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

theorem PositivityTheory.PfBern.ThmA.vecMul_trGL_unip {n : ℕ} (r : Fin (n + 1) → k) (c : Multiplicative (Fin n → k)) :
    vecMul r ((trGL (unip k n c) : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
      r + r (Fin.last n) • colVec c.toAdd := by sorry
