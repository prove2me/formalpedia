-- Prove2me | Theorems.hex_4d.hex_cb.Thm_QMAQCMASpecForr_claim_10_5
-- name    : QMAQCMASpecForr.claim_10_5
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T10:44:05.349642+00:00
-- url     : https://prove2.me/theorems/4dcb5f45-7be2-52c2-817f-3de1f7a4e893
-- title:
--   Claim 10.5 (proof of Lemma 10.3) (p. 45): number of quasi-even condensates at distance 2d
-- statement:
--   For every $(r,o)$-quasi-even condensate tuple $u$ and $d\ge0$, the number of $(r,o)$-quasi-even condensate tuples $w$ with $|u-w|=2d$ is at most $(2^{n+1})^{d/2+o}(r+d/2+o)^{d/2+o}$ (68).
--
--   Differences from the source:
--   - reading: |u - w| → the l^1 distance sum_x |u_x - w_x|; reason: the distance between Fock tuples in (66)
--   - encoding: l-boson space with the position Fock basis of (45) and momentum operators defined by (48) → C^{Fock n l} with coordinates the momentum Fock basis, momentum ladder operators acting as in (45), position operators by inverting (48); reason: Section 8.3: the momentum Fock basis is the exact analog of the position one; the Hadamard relation (48) holds in both descriptions, so the operators coincide
-- source:
--   arXiv:2511.09551v2, Claim 10.5 (proof of Lemma 10.3), p. 45

import Mathlib
import Definitions.hex_af.hex_0b.Def_QMAQCMASpecForr_Boson

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Claim 10.5** (proof of Lemma 10.3; arXiv:2511.09551v2, p. 45). For every `(r, o)`-quasi-even
condensate tuple `u` and `d ≥ 0`, the number of `(r, o)`-quasi-even condensate tuples `w` at
distance exactly `2d` from `u` is at most `(2^{n+1})^{d/2+o} (r + d/2 + o)^{d/2+o}` (68). -/
theorem claim_10_5 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (r : ℕ) (o : ℝ) (u : Fock n ℓ)
    (hu : IsQEC r o u) (d : ℕ) :
    ((Finset.univ.filter fun w : Fock n ℓ => IsQEC r o w ∧ l1dist u w = 2 * d).card : ℝ) ≤
      ((2 : ℝ) ^ (n + 1)) ^ ((d : ℝ) / 2 + o) * ((r : ℝ) + (d : ℝ) / 2 + o) ^ ((d : ℝ) / 2 + o) := by sorry

end QMAQCMASpecForr
