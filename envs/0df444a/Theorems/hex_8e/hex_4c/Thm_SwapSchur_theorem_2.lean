-- Prove2me | Theorems.hex_8e.hex_4c.Thm_SwapSchur_theorem_2
-- name    : SwapSchur.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:00.244022+00:00
-- url     : https://prove2.me/theorems/8e4c8c28-3ae6-5d2c-bb7c-5f263236f687
-- title:
--   Theorem 2: the SWAP-test protocol approximates the promised antisymmetric measurement to diamond error δ with at most 4k ln(3/δ) SWAP tests
-- statement:
--   Let $2\le k\le d$ and $0<\delta<1$, and set $L^*=\lceil k\ln(3/\delta)\rceil$, $L=\lceil(k-1)\ln(3/\delta)\rceil$, $T=L+\lceil\frac{2k(k-1)}{k+1}\ln(3/\delta)\rceil$. The SWAP-test protocol of Sec. VI on $k+1$ qudits with these parameters implements a channel $\mathcal F$ such that
--
--   1. $\tfrac12\|\mathcal F_{\rm ideal}\circ\mathcal K-\mathcal F\circ\mathcal K\|_\diamond\le\delta$ (Eq. (68));
--   2. every execution uses at most $T+L^*$ SWAP tests;
--   3. $T+L^*\le4k\ln(3/\delta)$ (Eq. (69)).
--
--   Differences from the source:
--   - reading: "The parameters of the above protocol can be chosen so that …" → stated at the choice (70)-(71); reason: the theorem says the guarantees hold for this choice
--   - reading: (1/2)‖F_ideal ∘ K − F ∘ K‖⋄ of a non-trace-preserving difference → for every reference dimension m and density ρ on ℂ^m ⊗ (ℂ^d)^{⊗(k+1)}, (1/2)‖(id ⊗ F_ideal∘K)(ρ) − (id ⊗ F∘K)(ρ)‖₁ ≤ δ; reason: for Hermiticity-preserving maps this supremum is the diamond norm
--   - reading: "Move the pair that produced this outcome to positions k and k + 1" → the relabelling that lists the other qudits in increasing order, then the tested pair; reason: the paper does not fix the order of the other qudits; later pairs are chosen uniformly and a final random permutation of the first k qudits is applied
--   - encoding: F_ideal(ρ) = Π_λ0 ρ Π_λ0 ⊗ |λ0⟩⟨λ0| + Π_λ1 ρ Π_λ1 ⊗ |λ1⟩⟨λ1| (Eq. (66)), qubit register → the measurement {Π_λ0, I − Π_λ0} with register Fin 2 (0 = λ0); Π_λ0 = Π⁻ of all k + 1 qudits; reason: Eq. (66) is the form on inputs satisfying (63), where I − Π_λ0 acts as Π_λ1; F_ideal is defined as the measurement {Π_λ0, I − Π_λ0} on p. 15
--   - encoding: an execution of the protocol → a finite list of transcripts (weight of the classical random choices, product of the operators met, classical record); probabilities are Σ w Re tr(KσK†); qudits 0-based; reason: Lean convention; every classical choice and every outcome is enumerated, so the channel and all probabilities are the paper's
-- source:
--   Brahmachari, Jakab, Pfister, Marvian, arXiv:2610.02103v1, Theorem 2, p. 15

import Mathlib
import Definitions.hex_da.hex_ef.Def_SwapSchur_Protocols

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace SwapSchur

open QAlgorithms.Schur

/-- **Theorem 2**, arXiv:2610.02103v1, p. 15. Let `2 ≤ k ≤ d` and `0 < δ < 1`. With
`L∗ = ⌈k ln(3/δ)⌉`, `L = ⌈(k − 1) ln(3/δ)⌉`, `T = L + ⌈(2k(k − 1)/(k + 1)) ln(3/δ)⌉` (Eqs. (70)-(71)),
the SWAP-test protocol of Sec. VI on `k + 1` qudits implements a channel `F` with
(i) `(1/2)‖F_ideal ∘ K − F ∘ K‖⋄ ≤ δ` (Eq. (68)),
(ii) at most `T + L∗` SWAP tests on every execution, and
(iii) `T + L∗ ≤ 4k ln(3/δ)` (Eq. (69)). -/
theorem theorem_2 {k d : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let Ls := LstarOf k δ
    let Lr := LrecOf k δ
    let T := TrecOf k δ
    DiamondClose (KBr.afterPromise (fIdeal d k)) (KBr.afterPromise (swapChannel d k Ls Lr T)) δ ∧
    (∀ b ∈ swapProtocol d k Ls Lr T, b.nswap ≤ T + Ls) ∧
    ((T : ℝ) + Ls ≤ 4 * k * Real.log (3 / δ)) := by sorry

end SwapSchur
