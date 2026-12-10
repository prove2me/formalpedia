-- Prove2me | Theorems.hex_95.hex_3c.Thm_Cycbp_not_inSig_F
-- name    : Cycbp.not_inSig_F
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:00:24.083103+00:00
-- url     : https://prove2.me/theorems/953c3453-c455-5e05-8515-2dba84c7cf75
-- title:
--   $F_k$ is not a combination of $k-2$ and $k$ (Lemma 2.3(a), Sylvester)
-- statement:
--   Let $k \ge 5$ be odd, $F_k = k^2 - 4k + 2$ and $\Sigma = \{\alpha(k-2) + \beta k : \alpha, \beta \in \mathbb N_0\}$. Then $F_k \notin \Sigma$.
-- source:
--   A. J. Lizardi, "The maximum running time of the $C_k$-bootstrap process for odd $k$, for every $n$" (November 2026), https://github.com/alejlizardi/ck-bootstrap-running-time (PDF: https://github.com/alejlizardi/ck-bootstrap-running-time/blob/main/paper/ck_running_time.pdf), Section 2 (Preliminaries), Lemma 2.3(a).

import Definitions.hex_6b.hex_26.Def_Cycbp_Sylvester
import Mathlib.NumberTheory.FrobeniusNumber

namespace Cycbp

theorem not_inSig_F {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) : ¬ InSig k (F k) := by sorry

end Cycbp
