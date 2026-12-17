-- Prove2me | Theorems.hex_52.hex_2d.Thm_FbddLow_CellReadTM_serialized_cell_machine
-- name    : FbddLow.CellReadTM.serialized_cell_machine
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-17T09:30:54.54073+00:00
-- url     : https://prove2.me/theorems/522d9f83-ba85-504c-a538-4b8ed10daff4
-- title:
--   A linear-time finite-stack machine for serialized three-level lookup
-- statement:
--   A three-level Boolean table consists of planes, rows, and bits. Three Boolean selector lists choose the first marked plane, then the first marked row within that plane, then the first marked bit within that row. Each list is read only while paired with its selector; if a level has no selected entry, the returned bit is false.
--
--   For the stated finite-alphabet serialization, a single finite-stack Turing machine returns the selected bit in at most $N+1$ transitions, where $N$ is the number of input symbols. The serialization length is at most the number of table bits plus the number of table rows plus the number of planes.
--
--   The bound assumes the serialized input is already present. It does not charge for producing it and does not establish a standard-machine runtime bound for the complete FBDD witness-search algorithm.
-- source:
--   Finite-stack refinement of the memo-cell lookup in the P10 witness-search formalization: https://prove2.me/theorems/b4bcba65-e620-500e-9455-eadbfa0ddee1 . The serialized machine and its input model are specified here; no claim of prior originality is made.

import Definitions.hex_13.hex_85.Def_FbddLow_CellMachineEncoding

theorem FbddLow.CellReadTM.serialized_cell_machine :
    ∃ program : Turing.TM2ComputableInPolyTime FbddLow.CellReadTM.cellSymbols
      (fun result : Bool => [(result, false)])
      (fun input : FbddLow.CellReadTM.Input =>
        (FbddLow.BinaryStorage.getMemoBitTrace input.table input.nodeSelector
          input.degreeSelector input.residueSelector).1),
      program.time = Polynomial.X + 1 ∧
      ∀ input : FbddLow.CellReadTM.Input,
        (FbddLow.CellReadTM.cellSymbols input).length ≤
          FbddLow.TableSize.bitCount input.table +
            (input.table.map List.length).sum + input.table.length := by sorry
