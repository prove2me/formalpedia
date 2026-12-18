-- Prove2me | Theorems.hex_d9.hex_b4.Thm_FullyConnectedAreaLaw_proposition_3
-- name    : FullyConnectedAreaLaw.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:27:18.768477+00:00
-- url     : https://prove2.me/theorems/d9b40b5b-ed65-5afd-b142-596454160990
-- title:
--   Proposition 3 — ‖Π_{≤z} H́^{(≥2)} Π_{≤z}‖ ≤ 2^{2k+2} g₁ z
-- statement:
--   Let $n$ qudits of dimension $d<n$ carry a $k$-local family $(h_Z)$ satisfying (S.5) (as in the standing model; no ground state enters). For any unit reference vectors $|0\rangle_i$, the RE decomposition of $(h_Z)$ with respect to them, and every real $z\ge0$:
--   $$\|\Pi_{\le z}\acute H^{(\ge2)}\Pi_{\le z}\|\le2^{2k+2}g_1z.$$
--
--   Differences from the source:
--   - reading: Σ_{Z∋i,i'} ‖h_Z‖ ≤ g₁/n for all i, i' ∈ Λ (S.5) → for all i ≠ i'; reason: at i = i' the bound would read Σ_{Z∋i}‖h_Z‖ ≤ g₁/n, contradicting the derivation of (S.6), which sums the pair bound over i' ∈ i^c
--   - generalization: P_i, Q_i, M built from the mean-field vectors |0⟩_i → any unit reference vectors e_i; reason: the proof uses only that the RE terms are centered, ⟨0|h́_{p,Z_p}|0⟩_i = 0 for i ∈ Z_p (S.129), which holds for any unit reference vectors; the mean-field vectors are an instance
--   - generalization: the standing ground-state and gap assumptions → no ground state or gap hypothesis; reason: the statement does not involve Ω or Δ and the proof uses neither
--   - reading: z (a deviation cutoff) → every real z ≥ 0; reason: Π_{≤z} is the spectral projector at a real threshold (Theorem 2 uses real z̃); for z < 0 the left side is 0 and the bound is meaningless
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Proposition 3, SI p. 15 (PDF 26)

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_e6.hex_a0.Def_FullyConnectedAreaLaw_Model
import Definitions.hex_0e.hex_b6.Def_FullyConnectedAreaLaw_Deviation
import Definitions.hex_a0.hex_63.Def_FullyConnectedAreaLaw_RE

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

open Classical

/-- **Proposition 3** (multi-site terms under `Π_{≤z}`). arXiv:2411.02140v3, Proposition 3,
SI p. 15 (PDF 26).

Standing model as in Lemma 2 (only the `k`-local family and (S.5) are used). For any unit
reference vectors `e_i` (the paper's `|0⟩_i`), the RE decomposition of `(h_Z)` with respect
to them, and every real `z ≥ 0`: `‖Π_{≤z} H́^{(≥2)} Π_{≤z}‖ ≤ 2^{2k+2} g₁ z`. -/
theorem proposition_3 {n d k : ℕ} (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d)
    (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (e : Fin n → Fin d → ℂ) (he : ∀ i, vnorm (e i) = 1) (z : ℝ) (hz : 0 ≤ z) :
    opNorm (piLe e z * reMulti e h * piLe e z) ≤ 2 ^ (2 * k + 2) * g1 * z := by sorry

end FullyConnectedAreaLaw
