-- Prove2me | Theorems.hex_d1.hex_cb.Thm_Ning2026AFK_copies_zeroSumFree
-- name    : Ning2026AFK.copies_zeroSumFree
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:17:38.971417+00:00
-- url     : https://prove2.me/theorems/d1cbebb7-5336-5134-8731-9f331e1e075a
-- title:
--   Copies on disjoint blocks stay zero-sumfree
-- statement:
--   If $s$ is zero-sumfree, then $t$ copies of $s$ placed on $t$ disjoint coordinate blocks form a zero-sumfree sequence.
-- source:
--   B. Ning, Counterexamples to the Alon-Friedland-Kalai conjecture, arXiv:2612.06621v1 (2026), Proof of Theorem 4

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

namespace Ning2026AFK

theorem copies_zeroSumFree {ι A : Type*} [AddCommGroup A] (s : ι → A) (hs : ZeroSumFree s)
    (t : ℕ) : ZeroSumFree (fun p : Fin t × ι => (Pi.single p.1 (s p.2) : Fin t → A)) := by sorry

end Ning2026AFK
