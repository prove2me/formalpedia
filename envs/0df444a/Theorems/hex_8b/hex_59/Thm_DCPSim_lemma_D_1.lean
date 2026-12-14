-- Prove2me | Theorems.hex_8b.hex_59.Thm_DCPSim_lemma_D_1
-- name    : DCPSim.lemma_D_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:28.656182+00:00
-- url     : https://prove2.me/theorems/8b59e0e5-2b34-519f-995b-e3ed3dc984ce
-- title:
--   Lemma D.1 — canonical remainders modulo a submodule in Howell normal form
-- statement:
--   Let $N\le\mathbb Z_m^d$ ($m\ge1$) have Howell normal form $H$ with pivot positions $j_1,\dots,j_r$ and pivots $p_1,\dots,p_r$. Every coset of $N$ contains exactly one vector $a$ with $0\le a_{j_i}<p_i$ for all $i$ (D.10), and the successive reduction of the pivot coordinates by the rows of $H$ ((D.11)) maps any vector to this representative of its coset.
--
--   Differences from the source:
--   - encoding: Z_m, a matrix H with nonzero rows → ZMod m with m ≥ 1 ([NeZero m]); H a list of (row, pivot column) pairs; reason: Z_m is a ring with m ≥ 1 elements; the pivot column of a row is its first nonzero entry
--   - reading: 'this vector can be computed by successively reducing the pivot coordinates using the rows of H' → the explicit reduction howellReduce H a lies in a + N and is reduced; reason: the procedure of the proof, Eq. (D.11)
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Lemma D.1, p. 36

import Mathlib
import Definitions.hex_99.hex_7d.Def_DCPSim_Howell

namespace DCPSim

/-- arXiv:2610.06811v1, Lemma D.1, p. 36 (canonical remainders). Let `N ≤ ℤ_m^d` have Howell
normal form `H` with pivot positions `j₁, …, j_r` and pivots `p₁, …, p_r`. Every coset of `N`
contains exactly one vector `a` with `0 ≤ a_{jᵢ} < pᵢ` for all `i` (D.10), and this vector is
obtained by successively reducing the pivot coordinates using the rows of `H`. -/
theorem lemma_D_1 {m d : ℕ} [NeZero m] (N : Submodule (ZMod m) (Fin d → ZMod m))
    (H : List ((Fin d → ZMod m) × Fin d)) (hH : IsHowellNF N H) :
    (∀ a : Fin d → ZMod m, ∃! b : Fin d → ZMod m, b - a ∈ N ∧ HowellReduced H b) ∧
    (∀ a : Fin d → ZMod m, howellReduce H a - a ∈ N ∧ HowellReduced H (howellReduce H a)) := by sorry

end DCPSim
