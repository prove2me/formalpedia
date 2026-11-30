-- Prove2me | Theorems.hex_61.hex_06.Thm_PositivityTheory_Rg_Sw_HSt_L3_det_first_cayley_block_ne_group
-- name    : PositivityTheory.Rg.Sw.HSt.L3.det_first_cayley_block_ne_group
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:13:56.066128+00:00
-- url     : https://prove2.me/theorems/61062d8c-5385-5f6a-b2a5-2a1236d15ad7
-- title:
--   L3: det first cayley block ne group
-- statement:
--   The L3 construction uses the det first cayley block ne group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/DetFirstCayleyBlockNeGroup.lean#L35-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/DetFirstCayleyBlockNeGroup.lean#L35-L68

import Definitions.hex_13.hex_93.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_VanishInv
import Definitions.hex_c8.hex_1e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TCMatB
import Definitions.hex_5e.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_DetFirstCayleyBlockNeGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.L3
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.HSt.L3.det_first_cayley_block_ne_group (x : M2 n) (hx : InG x) : (u1 x).det ≠ 0 := by sorry
