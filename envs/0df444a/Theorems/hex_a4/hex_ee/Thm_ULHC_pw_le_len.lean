-- Prove2me | Theorems.hex_a4.hex_ee.Thm_ULHC_pw_le_len
-- name    : ULHC.pw_le_len
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T04:05:50.000516+00:00
-- url     : https://prove2.me/theorems/a4ee469c-881a-4b69-a1dd-881f117c54fa
-- title:
--   ULHC: pw le len
-- statement:
--   The ULHC construction uses the pw le len property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/AlgComplete.lean#L79-L87
-- source:
--   https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/AlgComplete.lean#L79-L87

import Definitions.hex_4d.hex_33.Def_ULHC_Algorithm
import Definitions.hex_05.hex_73.Def_ULHC_Counts
import Definitions.hex_ee.hex_47.Def_ULHC_NearCA
import Definitions.hex_3d.hex_0f.Def_ULHC_AlgComplete
set_option autoImplicit true
open ULHC
open Finset
variable {V : Finset Pt}

theorem ULHC.pw_le_len {l : List Node} {M : ℕ} (h : ∀ x ∈ l, gw x ≤ M) :
    MP.pw gw l ≤ l.length * M := by sorry
