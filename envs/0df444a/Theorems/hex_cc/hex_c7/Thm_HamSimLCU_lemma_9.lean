-- Prove2me | Theorems.hex_cc.hex_c7.Thm_HamSimLCU_lemma_9
-- name    : HamSimLCU.lemma_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:24.147598+00:00
-- url     : https://prove2.me/theorems/ccc7a6a4-eddc-5671-a5d8-5cd4db3ef56e
-- title:
--   Lemma 9 (corrected: $|t|$) — Taylor remainder of $\prod_je^{-ia_jH_jt}$: $\|R_\ell\|\le\frac{(\sum_j|a_j|h|t|)^{\ell+1}}{(\ell+1)!}e^{\sum_q|a_q|h|t|}$
-- statement:
--   Let $a_1,\dots,a_M$ be real and $\|H_j\|\le h$, and let $F(t)=\prod_{j=1}^Me^{-ia_jH_jt}$ (ordered product). Then for every $\ell\ge0$ and real $t$,
--   $$\|R_\ell(F)(t)\|\le\frac{(\sum_j|a_j|h|t|)^{\ell+1}}{(\ell+1)!}\exp\Big(\sum_q|a_q|h|t|\Big),$$
--   where $R_\ell(F)(t)=F(t)-\sum_{p=0}^\ell F^{(p)}(0)t^p/p!$.
--
--   Differences from the source:
--   - correction: the bound with t → the bound with |t|; reason: for t < 0 and ℓ even the printed right side is negative, so the printed claim is false there (M = 1, a_1 = 1, H_1 = h = 1 on ℂ, t = −1, ℓ = 0: ‖R_0‖ = |e^{i} − 1| ≈ 0.96 > −e^{−1}); the proof (41)-(42) bounds by |a_j|h|t|; the paper uses only t ≥ 0, where both agree; excluded cases: none
--   - reading: R_ℓ(f), the remainder of the Taylor series of f truncated at order ℓ → F(t) − ∑_{p=0}^{ℓ} F^{(p)}(0) t^p/p! with entrywise derivatives; reason: the definition on p. 8
--   - generalization: H_j Hermitian (the paper's Hamiltonian terms, p. 1) → any complex matrices H_j with ‖H_j‖ ≤ h; reason: the lemma and its proof (41)-(42) use only the norm bound; Hermitian H_j are a special case
--   - generalization: H_j in ℂ^(2^n×2^n) → matrices over any finite index type ι; reason: the n-qubit case is ι = Fin (2^n)
-- source:
--   A. M. Childs, N. Wiebe, Hamiltonian Simulation Using Linear Combinations of Unitary Operations, arXiv:1202.5822v1, Lemma 9, p. 9

import Mathlib
import Definitions.hex_fd.hex_f4.Def_HamSimLCU_Basic

/-!
# Lemma 9 (arXiv:1202.5822v1, p. 9), with `|t|`

For real `a_j` and `‖H_j‖ ≤ h`, the remainder of the Taylor series (in `t`, at `0`) of
`F(t) = ∏_{j=1}^{M} e^{−i a_j H_j t}` truncated at order `ℓ` satisfies
`‖R_ℓ(F)(t)‖ ≤ (∑_j |a_j| h |t|)^{ℓ+1}/(ℓ+1)! · exp(∑_q |a_q| h |t|)`.
The printed bound has `t` in place of `|t|`; for `t < 0` and `ℓ` even its right side is negative,
and the paper uses only `t ≥ 0`, where both agree.
-/

namespace HamSimLCU

theorem lemma_9 {ι : Type*} [Fintype ι] [DecidableEq ι] (M ℓ : ℕ) (a : Fin M → ℝ)
    (H : Fin M → Matrix ι ι ℂ) (h : ℝ) (hH : ∀ j, SparseHamSim.opNorm (H j) ≤ h) (t : ℝ) :
    SparseHamSim.opNorm
        (taylorRemainder
          (fun s => ((List.finRange M).map fun j => SparseHamSim.evol (H j) (a j * s)).prod) ℓ t) ≤
      (∑ j, |a j| * h * |t|) ^ (ℓ + 1) / (Nat.factorial (ℓ + 1) : ℝ) *
        Real.exp (∑ q, |a q| * h * |t|) := by sorry

end HamSimLCU
