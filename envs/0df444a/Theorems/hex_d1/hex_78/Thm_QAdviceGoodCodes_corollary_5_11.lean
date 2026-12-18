-- Prove2me | Theorems.hex_d1.hex_78.Thm_QAdviceGoodCodes_corollary_5_11
-- name    : QAdviceGoodCodes.corollary_5_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:01:17.639912+00:00
-- url     : https://prove2.me/theorems/d17842e9-adf5-5e22-a3b3-d9ec83018404
-- title:
--   Corollary 5.11 (p. 14): measurement form of the Yamakawa-Zhandry convolution lemma
-- statement:
--   Let $V,W:\Sigma^n\to\mathbb C$, $F:\Sigma^n\to\Sigma^n$ and $GOOD\subseteq\Sigma^n\times\Sigma^n$ with $F(u+e)=u$ for $(u,e)\in GOOD$, $BAD=(\Sigma^n\times\Sigma^n)\setminus GOOD$, and let $\varepsilon,\delta$ satisfy
--   $$\sum_{(u,e)\in BAD}|\hat V(u)\hat W(e)|^2\le\varepsilon,\qquad\sum_z\Big|\sum_{(u,e)\in BAD:\,u+e=z}\hat V(u)\hat W(e)\Big|^2\le\delta$$
--   (the hypotheses of Lemma 5.10). Let $|\phi\rangle=\sum_eW(e)|e\rangle$, $|\psi\rangle=\sum_uV(u)|u\rangle$ with $\||\phi\rangle\|=\||\psi\rangle\|=1$, and $\mathcal P:\Sigma^n\to\{0,1\}$. If measuring the normalization of $|\Sigma|^{n/2}\sum_z(V(z)W(z))|z\rangle|0\rangle$ gives an outcome $z$ with $\mathcal P(z)=1$ with probability $p$, then measuring $(\mathrm{QFT}^{-1,\otimes n}_\Sigma\otimes\mathrm{id})\,U_F\,U_{\mathrm{add}}\,(\mathrm{QFT}^{\otimes n}_\Sigma\otimes\mathrm{QFT}^{\otimes n}_\Sigma)|\phi\rangle|\psi\rangle$ gives a (first-register) outcome $z$ with $\mathcal P(z)=1$ with probability at least $p-8(\sqrt\varepsilon+\sqrt\delta)$.
--
--   Differences from the source:
--   - encoding: "ε and δ the corresponding error parameters from Lemma 5.10" (a quoted lemma) → the two hypotheses of Lemma 5.10 stated as bounds ε, δ in the binders; reason: Lemma 5.10 is excluded as quoted from [YZ24]; its hypotheses are spelled out
--   - encoding: "the normalization of" the target vector → hypothesis that the target vector is nonzero; reason: its normalization, hence p, is undefined otherwise
--   - encoding: "produces an outcome z" for a state on two registers → z is the first-register outcome of a standard-basis measurement of both registers; reason: the target's second register is |0⟩; the outcome compared with 𝒫 is the first register
-- source:
--   arXiv:2602.09385v2, Corollary 5.11, p. 14

import Mathlib
import Definitions.hex_6c.hex_5f.Def_QAdviceGoodCodes_Fourier

set_option autoImplicit false

namespace QAdviceGoodCodes

/-- **Corollary 5.11** (arXiv:2602.09385v2, p. 14), with the hypotheses of Lemma 5.10 ([YZ24])
spelled out. Let `V, W : Σ^n → ℂ`, `F : Σ^n → Σ^n` and `GOOD ⊆ Σ^n × Σ^n` with `F(u + e) = u` for
all `(u, e) ∈ GOOD`, `BAD = (Σ^n × Σ^n) ∖ GOOD`, and let `ε, δ` bound
`∑_{(u,e) ∈ BAD} |V̂(u)Ŵ(e)|²` and `∑_z |∑_{(u,e) ∈ BAD, u+e=z} V̂(u)Ŵ(e)|²`. If
`‖|φ⟩‖ = ‖|ψ⟩‖ = 1` for `|φ⟩ = ∑_e W(e)|e⟩`, `|ψ⟩ = ∑_u V(u)|u⟩`, and measuring the normalization of
`|Σ|^{n/2} ∑_z (V(z)W(z))|z⟩|0⟩` gives an outcome `z` with `𝒫(z)` with probability `p`, then
measuring `(QFT^{−1,⊗n}_Σ ⊗ id) · U_F · U_add · (QFT^{⊗n}_Σ ⊗ QFT^{⊗n}_Σ)|φ⟩|ψ⟩` gives an outcome
`z` with `𝒫(z)` with probability at least `p − 8(√ε + √δ)`. -/
theorem corollary_5_11 {F : Type} [Field F] [Fintype F] [DecidableEq F] {n s : ℕ}
    (V W : Word (Fin n) s F → ℂ) (Fd : Word (Fin n) s F → Word (Fin n) s F)
    (GOOD : Set (Word (Fin n) s F × Word (Fin n) s F))
    (hGOOD : ∀ ue ∈ GOOD, Fd (ue.1 + ue.2) = ue.1) (ε δ : ℝ)
    (hε : errEps V W GOODᶜ ≤ ε) (hδ : errDelta V W GOODᶜ ≤ δ)
    (hφ : ∑ e, ‖W e‖ ^ 2 = 1) (hψ : ∑ u, ‖V u‖ ^ 2 = 1) (P : Word (Fin n) s F → Prop)
    (htgt : tgtNormSq V W ≠ 0) :
    tgtProb V W P - 8 * (Real.sqrt ε + Real.sqrt δ) ≤ yzProb V W Fd P := by sorry

end QAdviceGoodCodes
