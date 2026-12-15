-- Prove2me | Theorems.hex_4c.hex_fc.Thm_CatalyticLib_exec_ch_of_noCat
-- name    : CatalyticLib.exec_ch_of_noCat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T21:24:13.061163+00:00
-- url     : https://prove2.me/theorems/4cfc49cc-8d09-5cd8-8cfe-a60bd8e6144b
-- title:
--   Head-free programs leave the catalytic head in place
-- statement:
--   A register machine here has registers, a read-only input with a head, a catalytic tape with its own head, and an output list. Call a program head-free if none of its operations is `catL` or `catR`, the only two operations that move the catalytic head; reads and writes on the tape are allowed. This result says that every terminating run of a head-free program, from any start state $s$ to any final state $s'$, satisfies $s'.\mathrm{ch} = s.\mathrm{ch}$. In other words, the catalytic head ends exactly where it started.
-- source:
--   Elementary register-program lemmas with no single source; stated for the register language of the platform's catalytic matching development, which compiles to the machine model of H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, Computing with a full memory: catalytic space, STOC 2014, https://doi.org/10.1145/2591796.2591874

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_ac.hex_5b.Def_CatalyticLib_Frame

namespace CatalyticLib
open CatalyticMatching.General CatalyticMatching.Impl

/-- A program that contains no `catL` or `catR` operation ends any run with the catalytic head where it started. -/
theorem exec_ch_of_noCat {R : ℕ} {x : List Bool} {w : ℕ} {P : Prog R} {s s' : St R} {t : ℕ}
    (he : Exec x w P s s' t) (h : noCat P) : s'.ch = s.ch := by sorry

end CatalyticLib
