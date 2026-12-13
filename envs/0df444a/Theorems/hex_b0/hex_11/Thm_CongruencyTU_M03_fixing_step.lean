-- Prove2me | Theorems.hex_b0.hex_11.Thm_CongruencyTU_M03_fixing_step
-- name    : CongruencyTU.M03.fixing_step
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-13T17:19:04.165592+00:00
-- url     : https://prove2.me/theorems/b0117cb3-2713-5b04-9bc9-ffcf3f6ffe2b
-- title:
--   Fixing a zero coordinate by a rounded cost certificate for TU systems
-- statement:
--   Let x minimize w over a nonnegative TU system in n variables and z be feasible. Round the scaled costs down with scale (r+1)(n+1)/M, where M is the absolute cost at coordinate j. Suppose a nonnegative slack vector s represents the rounded objective gap from z on feasible points and the rounded cost at j equals its slack plus a combination of r slacks with coefficients of magnitude at most one. Some coordinate i has slack at least n+1 and xᵢ = 0.
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_c0.hex_a5.Def_CongruencyTU_Appendable
import Definitions.hex_e7.hex_5d.Def_CongruencyTU_Pattern
import Definitions.hex_9f.hex_46.Def_CongruencyTU_RamToolkit
import Definitions.hex_58.hex_82.Def_CongruencyTU_M03Data
import Definitions.hex_a9.hex_64.Def_CongruencyTU_M03Machine

open Matrix CongruencyTU CongruencyTU.M03 CongruencyTURam CongruencyTURam.M03P CongruencyTURam.Call

theorem CongruencyTU.M03.fixing_step {k n : ℕ} {T : Matrix (Fin k) (Fin n) ℤ} {b : Fin k → ℤ} {x z w c : Fin n → ℤ} {j : Fin n} (ht : T.IsTotallyUnimodular) (hz : T *ᵥ z ≤ b) (hx : T *ᵥ x ≤ b)
    (hmin : ∀ y, T *ᵥ y ≤ b → w ⬝ᵥ x ≤ w ⬝ᵥ y)
    (nonneg : ∀ y, T *ᵥ y ≤ b → 0 ≤ y)
    {r : ℕ} (a : Fin r → Fin n) (s : Fin n → ℤ) (hs : 0 ≤ s)
    (dual : ∀ y, T *ᵥ y ≤ b → c ⬝ᵥ y - c ⬝ᵥ z = s ⬝ᵥ y)
    (u : Fin r → ℤ) (hu : ∀ i, |u i| ≤ 1)
    (reconstruct : c j = s j + ∑ i, u i * s (a i))
    {M : ℤ} (hm : 0 < M) (peak : |w j| = M)
    (hc : ∀ i, c i = (((r : ℤ)+1)*((n : ℤ)+1))*w i / M) :
    ∃ i, (n : ℤ)+1 ≤ s i ∧ x i = 0 := by sorry
