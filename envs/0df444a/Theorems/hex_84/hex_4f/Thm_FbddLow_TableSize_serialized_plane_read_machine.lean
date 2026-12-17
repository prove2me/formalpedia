-- Prove2me | Theorems.hex_84.hex_4f.Thm_FbddLow_TableSize_serialized_plane_read_machine
-- name    : FbddLow.TableSize.serialized_plane_read_machine
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-17T08:42:40.138792+00:00
-- url     : https://prove2.me/theorems/844fb6bb-dbc0-5046-ab94-67c22fc4cb45
-- title:
--   A finite-stack machine for serialized plane selection
-- statement:
--   Let a table be a list of planes, each plane a list of Boolean rows, and let a Boolean selector be paired with the table. Read the table and selector in parallel, stopping when either list ends. The selected plane is the first whose selector bit is true; if there is none, it is the empty plane.
--
--   Encode each plane as a sequence of row-start markers and Boolean bits. Serialize the already paired planes and selector bits using one selector marker per paired plane. If the resulting input contains $N$ finite-alphabet symbols, there is a finite-stack Turing machine that outputs the selected plane in the stated encoding within
--
--   $$2N+2$$
--
--   machine transitions.
--
--   This result covers this serialized lookup and the cost of copying its output. It does not charge for constructing the serialized input and does not establish a standard-machine runtime bound for the complete FBDD witness-search algorithm.
-- source:
--   Finite-stack refinement of the lookup primitive in the P10 witness-search formalization: https://prove2.me/theorems/b4bcba65-e620-500e-9455-eadbfa0ddee1 . The finite-machine statement and its narrower input model are specified here; no claim of prior originality is made.

import Definitions.hex_8b.hex_a1.Def_FbddLow_RowMachineEncoding

theorem FbddLow.TableSize.serialized_plane_read_machine :
    ∃ program : Turing.TM2ComputableInPolyTime
      (fun input : List (List (List Bool)) × List Bool =>
        FbddLow.RowReadTM.encodeRows FbddLow.TableSize.encodePlane input.1 input.2)
      (fun result : List (List Bool) =>
        (FbddLow.TableSize.encodePlane result).map FbddLow.RowReadTM.tag)
      (fun input => (FbddLow.BinaryStorage.readTrace input.1 input.2).1),
      program.time = 2 * Polynomial.X + 2 := by sorry
