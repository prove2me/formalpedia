-- Prove2me | Theorems.hex_8b.hex_6c.Thm_BrickworkShadows_lemma_4
-- name    : BrickworkShadows.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:42:21.595108+00:00
-- url     : https://prove2.me/theorems/8b6cb7e1-61bc-5cb1-a25e-2376a98f04e2
-- title:
--   Lemma 4 — $t_{pb}=t_1+t_2$ and the recursions (31) for the traces (28)-(30) (corrected: recursion for $n\ge4$)
-- statement:
--   For $n=2M$ qubits and the traces $t_1,t_2,t_3$ of Eqs. (28)-(30): $t_{pb}(n)=t_1(n)+t_2(n)$ for every even $n\ge2$; for every even $n\ge4$, $t_1(n)=24t_3(n-2)$, $t_2(n)=24t_3(n-2)+60t_2(n-2)$, $t_3(n)=24t_1(n-2)+60t_3(n-2)$ (Eq. (31)); and $t_1(2)=0$, $t_2(2)=60$, $t_3(2)=24$ (Eq. (32)).
--
--   Differences from the source:
--   - correction: recursions (31) for n ≥ 2 → recursions for n = 2(M+1) ≥ 4; reason: at n = 2 the right-hand sides need t(0), which (28)-(30) do not define; the base values (32) are at n = 2; the relations hold exactly for n = 4, 6 (checked numerically)
--   - reading: (28)-(30) print the factors without their qubit positions → A on qubit 1, (1 + F_(2)) on (2,3), …, (n−2, n−1), B on qubit n; (4F_(2) − 1) on (1,2), …, (n−1, n); reason: the only layout for which t_pb = t₁ + t₂ (splitting the periodic brick (n,1) as 1⊗1 + F⊗F, up to the cyclic shift) and (32) hold; checked numerically
--   - encoding: n even, t_k(n) → M = n/2 with [NeZero M], lem4t1 M = t₁(2M), etc., complex traces; reason: Lean convention; same values
-- source:
--   arXiv:2211.09835v2, Lemma 4, p. 9

import Mathlib
import Definitions.hex_30.hex_5b.Def_BrickworkShadows_TwoCopyTraces

namespace BrickworkShadows

/-- arXiv:2211.09835v2, Lemma 4, p. 9: for `n = 2M` qubits, `t_pb(n) = t₁(n) + t₂(n)` for the traces
(28)-(30); the recursions (31) `t₁(n) = 24 t₃(n−2)`, `t₂(n) = 24 t₃(n−2) + 60 t₂(n−2)`,
`t₃(n) = 24 t₁(n−2) + 60 t₃(n−2)` hold for every even `n ≥ 4` (here `n = 2(M+1)`, `M ≥ 1`); and the
base values (32) are `t₁(2) = 0`, `t₂(2) = 60`, `t₃(2) = 24`. -/
theorem lemma_4 :
    (∀ (M : ℕ) [NeZero M], tPB M = lem4t1 M + lem4t2 M) ∧
    (∀ (M : ℕ) [NeZero M],
      lem4t1 (M + 1) = 24 * lem4t3 M ∧
      lem4t2 (M + 1) = 24 * lem4t3 M + 60 * lem4t2 M ∧
      lem4t3 (M + 1) = 24 * lem4t1 M + 60 * lem4t3 M) ∧
    lem4t1 1 = 0 ∧ lem4t2 1 = 60 ∧ lem4t3 1 = 24 := by sorry

end BrickworkShadows
