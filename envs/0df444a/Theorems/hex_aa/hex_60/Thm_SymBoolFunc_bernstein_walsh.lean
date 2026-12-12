-- Prove2me | Theorems.hex_aa.hex_60.Thm_SymBoolFunc_bernstein_walsh
-- name    : SymBoolFunc.bernstein_walsh
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:20.968838+00:00
-- url     : https://prove2.me/theorems/aa6036d9-511f-5312-ba3b-45c5bbdd2475
-- title:
--   Bernstein–Walsh lemma for a disk
-- statement:
--   Let $p\in\mathbb C[z]$ with $\deg p\le D$, let $z_0\in\mathbb C$, $\rho>0$ and $\Gamma\in\mathbb R$, and suppose $|p(z)|\le\Gamma$ for all $z$ with $|z-z_0|=\rho$. Then for every $z$ with $|z-z_0|\ge\rho$,
--   $$|p(z)|\le\Gamma\Bigl(\frac{|z-z_0|}{\rho}\Bigr)^D .$$
--
--   This is one of the classical tools of Section 3.6. It is used, for instance, in the proof of the angular count (Lemma 5.7) to bound a polynomial on a circle slightly outside the unit disk.
--
--   **Formalization Note.** The hypothesis is the bound on the boundary circle $|z-z_0|=\rho$ (equivalent, by the maximum principle, to the bound on the closed disk used in the paper).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.6, Classical tools (Bernstein–Walsh lemma for a disk). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/ClassicalTools.lean#L42-L85

import Mathlib

namespace SymBoolFunc

open Polynomial Metric
open scoped ComplexConjugate

theorem bernstein_walsh (p : ℂ[X]) {D : ℕ} (hD : p.natDegree ≤ D) (z₀ : ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) {Γ : ℝ} (hΓ : ∀ z : ℂ, ‖z - z₀‖ = ρ → ‖p.eval z‖ ≤ Γ) {z : ℂ}
    (hz : ρ ≤ ‖z - z₀‖) : ‖p.eval z‖ ≤ Γ * (‖z - z₀‖ / ρ) ^ D := by sorry

end SymBoolFunc
