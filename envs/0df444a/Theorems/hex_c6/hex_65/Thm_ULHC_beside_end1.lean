-- Prove2me | Theorems.hex_c6.hex_65.Thm_ULHC_beside_end1
-- name    : ULHC.beside_end1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:57:39.907319+00:00
-- url     : https://prove2.me/theorems/c6658c54-a742-4039-993f-5187a0840319
-- title:
--   ULHC: beside end1
-- statement:
--   The ULHC construction uses the beside end1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Near.lean#L297-L337
-- source:
--   https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Near.lean#L297-L337

import Definitions.hex_b7.hex_d1.Def_ULHC_Enum
import Definitions.hex_df.hex_ae.Def_ULHC_L57
import Definitions.hex_6a.hex_93.Def_ULHC_Created
import Definitions.hex_ff.hex_4b.Def_ULHC_Near
set_option autoImplicit true
open ULHC
open Finset
variable {V : Finset Pt} {F : Finset Edge} {c : Pt} {s : Side} {k : ℕ}
  (hs : Solid V) (x0 : Pt) (hconn : ∀ z ∈ V, Conn (GE V) x0 z)
  (hF : Deg2 V F) (hT : NoTypeIII V F) (hk : k % 2 = 0)
  (hcell : ∀ j ≤ k + 1, IsCell V (cellJ c s j)) (hpat : StripPat F c s (k + 2))
  (hsep : ¬ Conn F (back1 c s) (front1 c s))
include hs x0 hconn hF hT hk hcell hpat hsep
omit hs x0 hconn

theorem ULHC.beside_end1 (hb : outer1 (cellJ c s k) s ∈ F) (hf : outer1 (cellJ c s (k + 1)) s ∈ F)
    (hl : lat1 (nb (cellJ c s (k + 1)) (latA s)) s ∉ F) :
    ¬ NoTypeIII V (flipCol F c s (k + 2)) := by sorry
