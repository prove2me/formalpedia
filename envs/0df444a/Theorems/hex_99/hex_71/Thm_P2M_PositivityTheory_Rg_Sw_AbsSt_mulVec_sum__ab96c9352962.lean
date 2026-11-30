-- Prove2me | Theorems.hex_99.hex_71.Thm_P2M_PositivityTheory_Rg_Sw_AbsSt_mulVec_sum__ab96c9352962
-- name    : P2M_PositivityTheory_Rg_Sw_AbsSt_mulVec_sum__ab96c9352962
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:38:47.11654+00:00
-- url     : https://prove2.me/theorems/99711a6d-e900-5d18-a5c9-32c9bc35245c
-- title:
--   P2 M Positivity Theory Rg Sw Abs St mul Vec sum  ab96c9352962: P2 M Positivity Theory Rg Sw Abs St mul Vec sum  ab96c9352962
-- statement:
--   The P2 M Positivity Theory Rg Sw Abs St mul Vec sum  ab96c9352962 construction uses the P2 M Positivity Theory Rg Sw Abs St mul Vec sum  ab96c9352962 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/GenCoreP.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/GenCoreP.lean#L45-L48

import Mathlib
import Definitions.hex_05.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FarRightC
import Definitions.hex_76.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ImportsAlt
import Definitions.hex_36.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FarRightAlt
import Definitions.hex_ee.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousSecondCayleyBlockMap
import Definitions.hex_d0.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GenCoreP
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw GlobalTheory.Cont

theorem P2M_PositivityTheory_Rg_Sw_AbsSt_mulVec_sum__ab96c9352962 {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) (j : Fin N) :
    ∑ i, A j i * ∑ l, B i l * v l = ∑ l, (A * B) j l * v l := by sorry

alias «PositivityTheory».«Rg».«Sw».«AbsSt».«mulVec_sum'» := P2M_PositivityTheory_Rg_Sw_AbsSt_mulVec_sum__ab96c9352962
