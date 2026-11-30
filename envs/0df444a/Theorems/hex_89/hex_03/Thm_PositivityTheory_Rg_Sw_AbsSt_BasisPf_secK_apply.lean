-- Prove2me | Theorems.hex_89.hex_03.Thm_PositivityTheory_Rg_Sw_AbsSt_BasisPf_secK_apply
-- name    : PositivityTheory.Rg.Sw.AbsSt.BasisPf.secK_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:13:03.049521+00:00
-- url     : https://prove2.me/theorems/890308c8-4a02-5792-b9e1-b1516effef89
-- title:
--   Basis Pf: sec K apply
-- statement:
--   The Basis Pf construction uses the sec K apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/FirstCountableBlockMatrices.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/FirstCountableBlockMatrices.lean#L25-L26

import Mathlib
import Definitions.hex_16.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BasisA
import Definitions.hex_85.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FirstCountableBlockMatrices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.BasisPf
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.BasisPf.secK_apply (sL : PX m n →ₗ[ℂ] (GR n → ℂ)) (hc : ∀ Q, Continuous (sL Q)) (Q : PX m n) (k : KR n) :
    secK sL hc Q k = sL Q (k : GR n) := by sorry
