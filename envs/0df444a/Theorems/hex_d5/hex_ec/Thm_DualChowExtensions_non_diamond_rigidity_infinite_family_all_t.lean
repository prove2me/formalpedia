-- Prove2me | Theorems.hex_d5.hex_ec.Thm_DualChowExtensions_non_diamond_rigidity_infinite_family_all_t
-- name    : DualChowExtensions.non_diamond_rigidity_infinite_family_all_t
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:09:02.652191+00:00
-- url     : https://prove2.me/theorems/d5ec3cee-2b56-5005-bf59-97509d0f1a15
-- title:
--   Non diamond rigidity infinite family all t: **Theorem 6A (Infinite Unbounded Non-Diamond Rigidity Family on n ≥ 57t, All t ≥ 1):**
-- statement:
--   **Theorem 6A (Infinite Unbounded Non-Diamond Rigidity Family on n ≥ 57t, All t ≥ 1):**
--       For EVERY `t ≥ 1` and EVERY `n ≥ 57 * t`, the rank-4 paving matroids
--       `M_1^(t) = (4^(11t), 5^t, 8^t)` and `M_2^(t) = (6^(5t))` have pairwise-disjoint stressed
--       hyperplanes on `[n]`, IDENTICAL `Γ_M` and `tilde_Γ_M` (hence identical `(H*_M, F*_M)`),
--       yet unboundedly separated coloop extensions:
--       `Γ_{M_1^(t) ⊕ U_{1,1}}(z) - Γ_{M_2^(t) ⊕ U_{1,1}}(z) = -2 * t * z^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DualChowExtensions.non_diamond_rigidity_infinite_family_all_t` from `lean/DualChowExtensionsSharp.lean` (`ARR-2026-4QBJPPCHQF915APP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 &", AIRR.SCIENCE record ARR-2026-4QBJPPCHQF915APP, https://airr.science/papers/ARR-2026-4QBJPPCHQF915APP/ (DOI: 10.5281/zenodo.24731803) — lean/DualChowExtensionsSharp.lean#L1012-L1043

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem DualChowExtensions.non_diamond_rigidity_infinite_family_all_t (n t c3 a1 a2 a12 : Int)
    (ht : 1 ≤ t) (hn : 57 * t ≤ n) :
    let a3_1   : Int := c3 - (11 * t) * (4 - 1) - t * (10 - 1) - t * (56 - 1)
    let a13_1  : Int := 3 * c3 - (11 * t) * (12 - 4) - t * (30 - 5) - t * (168 - 8)
    let a23_1  : Int := 3 * c3 - (11 * t) * (12 - 6) - t * (30 - 10) - t * (168 - 28)
    let a123_1 : Int := 6 * c3 - (11 * t) * (24 - 12) - t * (60 - 20) - t * (336 - 56)
    let a3_2   : Int := c3 - (5 * t) * (20 - 1)
    let a13_2  : Int := 3 * c3 - (5 * t) * (60 - 6)
    let a23_2  : Int := 3 * c3 - (5 * t) * (60 - 15)
    let a123_2 : Int := 6 * c3 - (5 * t) * (120 - 30)
    let b2     := a2 - 1
    let b3_1   := a3_1 - 1
    let b3_2   := a3_2 - 1
    let b13_1  := a13_1 - a1 - a3_1 + 1
    let b13_2  := a13_2 - a1 - a3_2 + 1
    let b23_1  := a23_1 - a2 - a3_1 + 1
    let b23_2  := a23_2 - a2 - a3_2 + 1
    let b123_1 := a123_1 - a12 - a13_1 - a23_1 + a1 + a2 + a3_1 - 1
    let b123_2 := a123_2 - a12 - a13_2 - a23_2 + a1 + a2 + a3_2 - 1
    (11 * t) * 4 + t * 5 + t * 8 ≤ n
    ∧ (5 * t) * 6 ≤ n
    ∧ b123_1 = b123_2
    ∧ b13_1 + b23_1 = b13_2 + b23_2
    ∧ (b2 + b3_1 + b13_1 + b23_1) - (b2 + b3_2 + b13_2 + b23_2) = -2 * t := by sorry
