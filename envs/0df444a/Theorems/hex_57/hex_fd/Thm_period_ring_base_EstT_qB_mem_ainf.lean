-- Prove2me | Theorems.hex_57.hex_fd.Thm_period_ring_base_EstT_qB_mem_ainf
-- name    : period_ring_base.EstT.qB_mem_ainf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:21:52.142592+00:00
-- url     : https://prove2.me/theorems/57fd5544-f36b-5f91-9f3b-f9a47f158286
-- title:
--   Est T: q B mem ainf
-- statement:
--   The Est T construction uses the q B mem ainf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/ThetaAlgebraMap/ThAlgebraMap.lean#L16-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/ThetaAlgebraMap/ThAlgebraMap.lean#L16-L39

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_54.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_ThetaAlgebraMap_ThAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open period_ring_base.EstT
variable {l : ℕ} [Fact l.Prime]

theorem period_ring_base.EstT.qB_mem_ainf (q : ℚ_[l]) : qB l q ∈ Ainf' l := by sorry
