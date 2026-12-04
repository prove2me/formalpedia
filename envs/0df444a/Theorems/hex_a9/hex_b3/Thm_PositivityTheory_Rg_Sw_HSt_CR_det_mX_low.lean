-- Prove2me | Theorems.hex_a9.hex_b3.Thm_PositivityTheory_Rg_Sw_HSt_CR_det_mX_low
-- name    : PositivityTheory.Rg.Sw.HSt.CR.det_mX_low
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:47.693328+00:00
-- url     : https://prove2.me/theorems/a9b3a1f2-fc46-5148-9793-77fa579f8884
-- title:
--   CR: det m X low
-- statement:
--   The CR construction uses the det m X low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/DifferentiableAtFirstCayleyBlock.lean#L170-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/DifferentiableAtFirstCayleyBlock.lean#L170-L174

import Definitions.hex_b7.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolomorphicScalarSection
import Definitions.hex_fd.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_DifferentiableAtFirstCayleyBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CR
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem PositivityTheory.Rg.Sw.HSt.CR.det_mX_low (Q : Matrix (Fin n) (Fin n) ℂ) : (mX 1 Q 0 1 : M2 n).det = 1 := by sorry
