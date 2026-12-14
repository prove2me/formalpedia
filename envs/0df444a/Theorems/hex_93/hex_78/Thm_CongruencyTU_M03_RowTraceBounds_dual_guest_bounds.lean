-- Prove2me | Theorems.hex_93.hex_78.Thm_CongruencyTU_M03_RowTraceBounds_dual_guest_bounds
-- name    : CongruencyTU.M03.RowTraceBounds.dual_guest_bounds
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-14T21:16:38.854034+00:00
-- url     : https://prove2.me/theorems/9378a6b9-c99a-5cfd-aba2-f52f6a9e28ca
-- title:
--   Layer 3 dual guest parameter, bit-size, and value-recovery bounds
-- statement:
--   For every perturbed objective query u in RowSolver, the Layer 2 dual guest input length plus RHS bit size is bounded by dualParamPoly(len J) independently of bitSize b, its total bit size is bounded by dualBitPoly(bitSize J), and any BoundedValueSpec dual minimizer recovers boxedOptVal T b U u with explicit magnitude bound.
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_ab.hex_1d.Def_CongruencyTU_M03RowMath
import Definitions.hex_e5.hex_1a.Def_CongruencyTU_M03ValueSpec
import Definitions.hex_8a.hex_40.Def_CongruencyTU_M03RowRam

open Matrix Polynomial CongruencyTU CongruencyTU.M03 CongruencyTU.M03.RowTraceBounds
set_option autoImplicit false

theorem CongruencyTU.M03.RowTraceBounds.dual_guest_bounds {k n : ℕ}
    {T : Matrix (Fin k) (Fin n) ℤ} {b : Fin k → ℤ} {c u : Fin n → ℤ}
    (ht : T.IsTotallyUnimodular) (hc : ∀ j, |c j| ≤ 1)
    (hu : u = rowPerturb c ∨ ∃ j₀, u = rowPerturb c + Pi.single j₀ 1)
    {Wb : ℕ} (hb : ∀ i, |b i| ≤ (Wb : ℤ))
    (hne : ∃ x, T *ᵥ x ≤ b ∧ ∀ j, |x j| ≤ (n : ℤ) * (Wb : ℤ)) :
    let J := [(k : ℤ), (n : ℤ)] ++ encMat T ++ encVec b ++ encVec c
    let U : ℤ := (n : ℤ) * (Wb : ℤ)
    let Ap := boxA T
    let hp := boxH T b U
    let wp := boxW (k := k) u
    let Wu : ℕ := Finset.univ.sup fun j : Fin (n + (k + n)) => (wp j).natAbs
    let Ud : ℤ := ((k + n : ℕ) : ℤ) * (Wu : ℤ)
    let Ad := boxA Apᵀ
    let hd := boxH Apᵀ wp Ud
    let wd := boxW (k := n + (k + n)) (-hp)
    let Jd := stdInput Ad hd wd
    Ad.IsTotallyUnimodular ∧ (∃ y, StdFeasible Ad hd y) ∧ StdBounded Ad hd ∧
    (Jd.length + bitSize (encVec hd) ≤ dualParamPoly.eval J.length) ∧
    (bitSize Jd ≤ dualBitPoly.eval (bitSize J) ∨
      Wb ≠ Finset.univ.sup (fun i : Fin k => (b i).natAbs)) ∧
    (∀ y, StdMin Ad hd wd y →
      (Ud * (∑ j, (-hp) j) - wd ⬝ᵥ y) - U * (∑ j, u j) = TardosLoop.boxedOptVal T b U u ∧
      |wd ⬝ᵥ y| ≤ Ud * ((k + n : ℤ) * ((1 + n * n + 2 * n : ℕ) : ℤ) * Wb) +
        2 * (n : ℤ) * ((2 : ℤ) ^ (n + 2) + 1) * U) := by sorry
