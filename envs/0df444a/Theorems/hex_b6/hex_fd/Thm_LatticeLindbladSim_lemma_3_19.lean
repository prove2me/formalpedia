-- Prove2me | Theorems.hex_b6.hex_fd.Thm_LatticeLindbladSim_lemma_3_19
-- name    : LatticeLindbladSim.lemma_3_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:23.377155+00:00
-- url     : https://prove2.me/theorems/b6fdab15-4aa0-5a48-aaed-6a87b10a92b5
-- title:
--   Lemma 3.19 (corrected: excitation-step term) — ‖W̃ − W‖ ≤ e^{CKn_cpδ}(3K²t₀δ + CKn_cpδ)
-- statement:
--   There is a universal constant $C>0$ such that in the setting of Section 3.5.2 (as in Lemma 3.16, $t_0=T_0\delta$) and for every cutoff $n_c\ge1$ (p. 18), the operators $W=\sum_{a,b\in B^{\le n_c}}|ex(b),ex(a)\rangle\langle ex(b),ex(a)|\otimes R^{(\delta)}_{a,b}$ (Eq. (87)) and $\tilde W$ (Eq. (93)), built from $\tilde R^{(\delta)}_{a,b}=\big(\prod_{k=q}^{1}e^{s_kQ}R_{a_k,b_k}(L_{j_k})\big)e^{s_0Q}$ (Eq. (92)) with $\mathrm{TimeDiff}(a,b)=(s_0,\dots,s_q)$, $\mathrm{ExType}(a,b)$ of Definition 3.18 and $Q=-iH-D$ (Eq. (88)), satisfy $\|\tilde W-W\|\le e^{CKn_cp\delta}\big(3K^2t_0\delta+CKn_cp\delta\big)$.
--
--   Differences from the source:
--   - correction: ‖W̃ − W‖ ≤ 3K²t₀δ → ‖W̃ − W‖ ≤ exp(C K n_c p δ)·(3K²t₀δ + C K n_c p δ) for a universal C; reason: false as printed. Counterexample: K = 2, h_1 = h_2 = 0, L_1 = L_2 = |0⟩⟨1| on one qubit, p = 1, a one excitation at (j,τ) with j the factor applied last in its step, b = 0, δ = 10⁻⁴, T₀ = 100: ‖R̃_{a,b} − R_{a,b}‖ ≈ 4.98·10⁻⁵ > 3K²t₀δ = 1.2·10⁻⁵ (also δ = 10⁻³, T₀ = 20: 4.97·10⁻⁴ > 2.4·10⁻⁴). At an excitation step R_{a,b} keeps the other jumps' factors e^{−iδh_j}R_{0,0}(L_j), which Eq. (92) drops (Eq. (95) is not an identity): an O(Kδ) error per excitation step, at most 2n_cp steps; the exponential absorbs the growth of e^{−δQ} at same-step gaps. In the regime t₀Kn_cp ≤ 1 of Lemmas 3.15/3.22 the bound is 3K²t₀δ + O(Kn_cpδ)
--   - reading: TimeDiff(a,b) = {(τ'_1−1)δ, (τ'_2−τ'_1−1)δ, …} (Eq. (90)) with q+1 entries s_0..s_q in Eq. (92) → s_0 = (τ'_1 − 1)δ, s_k = (τ'_{k+1} − τ'_k − 1)δ, final gap s_q = (T₀ − τ'_q)δ; a same-step gap is −δ; reason: Eq. (92) applies e^{s_qQ} after the last jump, so the last entry is the final gap to T₀
--   - reading: order of the factors within one time step and R_{a,b}(L) in Eq. (92) → factor j = 1 applied first in Û_τ (as in Lemma 3.16); R_{a,b}(L) is Lemma 3.11's R^(δ)_{a,b}(L); reason: matches the sort 'same τ, increasing j' (p. 19) and the left-to-right order of Eq. (92)
--   - encoding: |ex(b), ex(a)⟩ → the pair of ancilla configurations (b, a); reason: ex is an injective re-encoding (Definition 3.14)
--   - generalization: Section 3.5.2 setting with O(1)-local h_j, L_j → no locality assumption on h_j, L_j (CollSetting.Admissible without Local); reason: the statement involves no constant depending on the locality and holds for all operators; with locality it is the source statement
-- source:
--   arXiv:2609.36203v1, Lemma 3.19, p. 21

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation
import Definitions.hex_29.hex_26.Def_LatticeLindbladSim_Collision
import Definitions.hex_0b.hex_81.Def_LatticeLindbladSim_Compressed

set_option autoImplicit false

namespace LatticeLindbladSim

/-- **Lemma 3.19** (arXiv:2609.36203v1, p. 21), corrected: the printed bound `‖W̃ − W‖ ≤ 3K²t₀δ` misses
an excitation-step term. There is a universal constant `C > 0` such that in the setting of
Section 3.5.2, for every cutoff `n_c ≥ 1` (p. 18), the operators `W` (Eq. (87)) and `W̃` (Eqs. (92)–(93), with
`TimeDiff`, `ExType` of Definition 3.18 and `Q = −iH − D`) satisfy
`‖W̃ − W‖ ≤ e^{C K n_c p δ} (3K²t₀δ + C K n_c p δ)`. -/
theorem lemma_3_19 :
    ∃ Cc : ℝ, 0 < Cc ∧
      ∀ (n d : ℕ) (C : CollSetting n d), C.Admissible → ∀ nc : ℕ, 1 ≤ nc →
        opNorm (C.Wtilde nc - C.Wop nc) ≤
          Real.exp (Cc * C.K * nc * C.p * C.δ) *
            (3 * (C.K : ℝ) ^ 2 * C.t0 * C.δ + Cc * C.K * nc * C.p * C.δ) := by sorry

end LatticeLindbladSim
