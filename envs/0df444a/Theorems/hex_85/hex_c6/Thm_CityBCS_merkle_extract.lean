-- Prove2me | Theorems.hex_85.hex_c6.Thm_CityBCS_merkle_extract
-- name    : CityBCS.merkle_extract
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:52.465456+00:00
-- url     : https://prove2.me/theorems/85c627e1-9751-5052-8aa9-1c1eff6d4e20
-- title:
--   Straight-line extraction for Merkle commitments in the random-oracle model
-- statement:
--   Let $G:R\times R\to R$ be a uniformly random compression function. A two-stage adversary first outputs a root $rt$ after at most $q_1$ queries (commit stage), then, given its state, outputs a position $b\in\{0,1\}^d$, a value $v$ and an authentication path $s$ after at most $q_2$ further queries (opening stage). The fixed extractor `merkleExt` reads only the commit stage's query trace and $rt$ and walks down the tree along $b$. Then
--   $$\Pr\big[(b,v,s)\text{ is a valid opening for }rt\ \wedge\ v\ne\mathsf{merkleExt}(\mathit{tr}_{\mathrm{commit}},d,rt,b)\big]\le\frac{3T^2}{2|R|},\qquad T=q_1+q_2+d.$$
--
--   The explicit constant is this mission's conservative accounting, not copied from the source.
-- source:
--   A. Chiesa, E. Yogev, Building Cryptographic Proofs from Hash Functions, 2024, https://snargsbook.org (Merkle straight-line extraction); E. Ben-Sasson, A. Chiesa, N. Spooner, Interactive Oracle Proofs, TCC 2016-B, https://eprint.iacr.org/2016/116 (Merkle extraction lemma)

import Mathlib
import Definitions.hex_81.hex_7c.Def_CityBCS

namespace CityBCS

/-- **Straight-line extraction for Merkle commitments in the ROM.** Against a two-stage
adversary whose commit stage makes at most `q₁` and whose opening stage at most `q₂`
queries to a uniform `G : R × R → R`, the fixed extractor `merkleExt`, run on the commit
stage's query trace and root only, predicts every later valid opening except with
probability at most `3T²/(2|R|)`, where `T = q₁ + q₂ + d`. -/
theorem merkle_extract {R : Type} [Fintype R] [DecidableEq R] (d q₁ q₂ : ℕ)
    (A : MerkleAdv R d) (hA : A.Bounded q₁ q₂) :
    advMerkleExt A ≤ (3 * ((q₁ + q₂ + d : ℕ) : ℝ) ^ 2) / (2 * Fintype.card R) := by
  sorry

end CityBCS
