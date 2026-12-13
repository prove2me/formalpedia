-- Prove2me | Theorems.hex_c8.hex_71.Thm_BoundInfo_lemma_C_1
-- name    : BoundInfo.lemma_C_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:19:09.599795+00:00
-- url     : https://prove2.me/theorems/c871572e-41cc-5b3e-89d5-c4c8b5fd6d9d
-- title:
--   Lemma C.1 (tensorization of the less-noisy order)
-- statement:
--   Let $P_{Z|T}$ and $P_{J|T}$ be channels with the same finite input alphabet. If $P_{Z|T}\succeq_{\rm ln}P_{J|T}$, then for every $n$ the memoryless product channels satisfy $P_{Z^n|T^n}\succeq_{\rm ln}P_{J^n|T^n}$.
--
--   Differences from the source:
--   - encoding: less-noisy order: every finite U (Definition B.1) → LessNoisy quantifies over U = Fin k for every k ∈ ℕ; reason: every finite alphabet is some Fin k up to relabelling
--   - encoding: random variables and channels of the paper → laws and stochastic matrices as real functions on finite types with IsLaw / IsChannel hypotheses; reason: Lean representation; same objects
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Lemma C.1, p. 9

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Lemma C.1 (Tensorization), arXiv:2607.25838v2, p. 9: if `P_{Z|T} ⪰ln P_{J|T}`, then for
every `n`, `P_{Zⁿ|Tⁿ} ⪰ln P_{Jⁿ|Tⁿ}` for the memoryless product channels. -/
theorem lemma_C_1 {T Z J : Type*} [Fintype T] [Fintype Z] [Fintype J]
    (WZ : T → Z → ℝ) (WJ : T → J → ℝ) (hZ : IsChannel WZ) (hJ : IsChannel WJ)
    (h : LessNoisy WZ WJ) (n : ℕ) :
    LessNoisy (prodChannel n WZ) (prodChannel n WJ) := by sorry

end BoundInfo
