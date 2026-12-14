-- Prove2me | Theorems.hex_ba.hex_2a.Thm_CongruencyTU_M03_EllipsoidAlgo_thresholdDecide_iff
-- name    : CongruencyTU.M03.EllipsoidAlgo.thresholdDecide_iff
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-14T02:36:07.90653+00:00
-- url     : https://prove2.me/theorems/ba2a0a27-2327-5e05-8da6-65724e6d252d
-- title:
--   Exactness of the pure-integer dyadic ellipsoid threshold decision procedure
-- statement:
--   For any boxed totally unimodular inequality system Hx ≤ b with an integer minimizer x of uᵀx satisfying |xⱼ| ≤ B, the pure-integer decision procedure thresholdDecide(B, H, b, u, k) returns true if and only if uᵀx ≤ k.
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_ab.hex_1d.Def_CongruencyTU_M03RowMath

open Matrix CongruencyTU CongruencyTU.M03 CongruencyTU.M03.EllipsoidAlgo

theorem CongruencyTU.M03.EllipsoidAlgo.thresholdDecide_iff {m d : ℕ} (B : ℕ)
    {H : Matrix (Fin m) (Fin d) ℤ} {b : Fin m → ℤ} {u x : Fin d → ℤ} {k : ℤ}
    (hH : H.IsTotallyUnimodular) (hx : H *ᵥ x ≤ b) (hbox : ∀ j, |x j| ≤ (B : ℤ))
    (hopt : ∀ z, H *ᵥ z ≤ b → u ⬝ᵥ x ≤ u ⬝ᵥ z) :
    thresholdDecide B H b u k = true ↔ u ⬝ᵥ x ≤ k := by sorry
