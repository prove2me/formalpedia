-- Prove2me | Theorems.hex_b0.hex_c5.Thm_CityCoin_naor_binding
-- name    : CityCoin.naor_binding
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T02:14:17.425957+00:00
-- url     : https://prove2.me/theorems/b0c58459-51ee-5814-97d8-22249ee1549e
-- title:
--   Naor's commitment is statistically binding
-- statement:
--   For every generator $G:S\to V$ into a finite additive group and every committer, the rewinding binding reduction succeeds with probability at most $|S|^2/|V|$ over the receiver's uniform key. For $S=\{0,1\}^n$, $V=\{0,1\}^{3n}$ this is $2^{-n}$.
-- source:
--   Naor, Bit Commitment Using Pseudorandomness, J. Cryptology 4(2), 1991, https://doi.org/10.1007/BF00196774, binding claim

import Mathlib
import Definitions.hex_0f.hex_cd.Def_CityCoin

namespace CityCoin

/-- **Naor's commitment is statistically binding.** For any generator `G : S → V` into a
finite additive group and any committer, the rewinding reduction breaks binding with
probability at most `|S|² / |V|` over the honest receiver's uniform key. (For Naor's
parameters `S = {0,1}ⁿ`, `V = {0,1}³ⁿ` this is `2⁻ⁿ`.) -/
theorem naor_binding {S V : Type} [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    [AddCommGroup V] (G : S → V) (A : Committer (naor G)) :
    advBind (naor G) A ≤ (Fintype.card S : ℝ) ^ 2 / Fintype.card V := by sorry

end CityCoin
