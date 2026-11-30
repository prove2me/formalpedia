-- Prove2me | Theorems.hex_d9.hex_ab.Thm_TunnellMap_Examples41_reconstructFromHeld_eq_inverseByRerun_body
-- name    : TunnellMap.Examples41.reconstructFromHeld_eq_inverseByRerun_body
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:15:00.399131+00:00
-- url     : https://prove2.me/theorems/d9ab972f-ed82-5598-8489-8c1319b11617
-- title:
--   Examples41: reconstruct From Held eq inverse By Rerun body
-- statement:
--   The reconstruction step is literally the tail of `inverseByRerun`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41CanonicalRerun.lean#L90-L97
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41CanonicalRerun.lean#L90-L97

import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
import Definitions.hex_ab.hex_42.Def_TunnellMap_InverseByRerun
import Definitions.hex_c9.hex_25.Def_TunnellMap_Examples41CanonicalRerun
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000

theorem TunnellMap.Examples41.reconstructFromHeld_eq_inverseByRerun_body
    (held : Triple → Option (BResidual 41 × IncidentRecord))
    (fallback : BResidual 41) (y : AResidual 41) :
    (held (canonicalTargetLift (residualTargetLift y))).elim fallback
        (fun p => signActB (targetLiftSign (residualTargetLift y) * p.2.sign) p.1) =
      (reconstructFromHeld held y).getD fallback := by sorry
