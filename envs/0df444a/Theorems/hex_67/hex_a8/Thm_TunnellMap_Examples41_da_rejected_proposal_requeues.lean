-- Prove2me | Theorems.hex_67.hex_a8.Thm_TunnellMap_Examples41_da_rejected_proposal_requeues
-- name    : TunnellMap.Examples41.da_rejected_proposal_requeues
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:14:25.730925+00:00
-- url     : https://prove2.me/theorems/67a8698c-6445-5f48-bc58-0335a2b6f6a2
-- title:
--   Examples41: da rejected proposal requeues
-- statement:
--   **Rejection.**  If the target already holds a better record the generated
--   proposal is rejected, the source is re-queued, and its generator cursor has
--   nevertheless advanced, so the next step proposes the following record.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L315-L333
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L315-L333

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000

theorem TunnellMap.Examples41.da_rejected_proposal_requeues
    (frames : FrameFamily 41) (hf : frames s2 = frame41) :
    ∃ E : DARun 41, step frames contestedRun = some E ∧
      E.queue = [s2] ∧
      E.gen s2 = ⟨6, [genRecord2]⟩ ∧
      E.assigned s2 = none ∧
      E.held genRecord1.target = some (s2, betterRecord) := by sorry
