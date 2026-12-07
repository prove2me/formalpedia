-- Prove2me | Theorems.hex_68.hex_db.Thm_AdessoEoF_theorem_S1
-- name    : AdessoEoF.theorem_S1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:33.551245+00:00
-- url     : https://prove2.me/theorems/68db1b50-8855-5011-a57a-0ad1bcd4439d
-- title:
--   Theorem S1 — singular-value defect inequality $G_t(C)\ge\sum_n(n+1)((tc_n-c_{n+1})_+)^2$
-- statement:
--   Let $0<t\le1$ and let $C=(C_{mn})$ be a normalized Hilbert–Schmidt coefficient operator on $\ell^2(\mathbb N)$ (the coefficient matrix of a two-mode pure state $\sum_{m,n}C_{mn}|m,n\rangle$) with finite local mean energies $\sum_{m,n}m|C_{mn}|^2<\infty$ and $\sum_{m,n}n|C_{mn}|^2<\infty$. If $c_0\ge c_1\ge\cdots$ are its singular values, then
--
--   $$
--   G_t(C)=\|ta^\dagger C-Ca^\dagger\|_2^2\;\ge\;\sum_{n=0}^\infty(n+1)\big((tc_n-c_{n+1})_+\big)^2 .
--   $$
--
--   This removes the dependence of the EPR functional on the Schmidt bases and is the first step of the proof of Theorem 1.
--
--   Differences from the source:
--   - encoding: the decreasing singular values $c_n$ of $C$ → the coefficient sequence of a Schmidt decomposition $C=\sum_l c_lu_lv_l^{\mathsf T}$ with $c$ antitone; reason: an antitone Schmidt sequence lists every singular value with multiplicity, padded by zeros
--   - encoding: real series → sums of nonnegative terms in $[0,\infty]$; reason: same values; a divergent sum is $\infty$
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, Theorem S1, p. 7, Eq. (S8)

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_e7.hex_74.Def_AdessoEoF_Fock

open scoped ENNReal

namespace AdessoEoF

/-- **Theorem S1 (singular-value defect inequality).** arXiv:2608.01909v3, Theorem S1, p. 7,
Eq. (S8). Let `0 < t ≤ 1` and let `C` be a normalized Hilbert–Schmidt coefficient operator on
`ℓ²(ℕ)` with finite local mean energies `∑ m |C_{mn}|² < ∞`, `∑ n |C_{mn}|² < ∞`. If `c` lists its
singular values in decreasing order (a Schmidt decomposition `C = ∑ₗ cₗ uₗ vₗᵀ` with `c`
antitone), then `G_t(C) = ‖t a†C − C a†‖₂² ≥ ∑ₙ (n+1)((t cₙ − c_{n+1})_+)²`. -/
theorem theorem_S1 (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (C : ℕ → ℕ → ℂ)
    (hC : HasSum (fun p : ℕ × ℕ => ‖C p.1 p.2‖ ^ 2) 1)
    (hEA : ∑' p : ℕ × ℕ, ENNReal.ofReal ((p.1 : ℝ) * ‖C p.1 p.2‖ ^ 2) < ⊤)
    (hEB : ∑' p : ℕ × ℕ, ENNReal.ofReal ((p.2 : ℝ) * ‖C p.1 p.2‖ ^ 2) < ⊤)
    (c : ℕ → ℝ) (u v : ℕ → ℕ → ℂ) (hS : IsSchmidt C c u v) (hc : Antitone c) :
    defectSum t c ≤ Gt t C := by sorry

end AdessoEoF
