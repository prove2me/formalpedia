-- Prove2me | Theorems.hex_d2.hex_bb.Thm_CityCoin_blum_receiver
-- name    : CityCoin.blum_receiver
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T02:14:17.303942+00:00
-- url     : https://prove2.me/theorems/d2bbcffa-404f-5bfe-9f74-e386214bf375
-- title:
--   Blum's coin flip against a malicious receiver
-- statement:
--   With an honest committer, the bias $|\Pr[a\oplus b=1]-\tfrac12|$ of Blum's protocol equals exactly half the hiding advantage of the receiver.
-- source:
--   Blum, Coin Flipping by Telephone, CRYPTO 1981, https://www.iacr.org/cryptodb/data/paper.php?pubkey=917

import Mathlib
import Definitions.hex_0f.hex_cd.Def_CityCoin

namespace CityCoin

/-- **Blum's coin flip against a malicious receiver.** With an honest committer, the bias of
the output of Blum's protocol is exactly half the hiding advantage of the receiver. -/
theorem blum_receiver (Cm : Commit) (A : Receiver Cm) :
    |prob (fun w : A.Ω × Bool × Cm.ρ => blumOutHonestCommitter Cm A w = true) - 1 / 2| =
      advHide Cm A / 2 := by sorry

end CityCoin
