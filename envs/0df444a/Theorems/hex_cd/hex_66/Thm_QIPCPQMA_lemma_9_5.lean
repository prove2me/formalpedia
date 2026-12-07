-- Prove2me | Theorems.hex_cd.hex_66.Thm_QIPCPQMA_lemma_9_5
-- name    : QIPCPQMA.lemma_9_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:34.461492+00:00
-- url     : https://prove2.me/theorems/cd665d2a-336f-5bab-8deb-260132cdc7e4
-- title:
--   Lemma 9.5 — the PCPP check in the measurement procedure (corrected: oracle register $\mathsf X$)
-- statement:
--   In the setting of Section 3, let $h(x)=f(KE_WD_W(x))$ and let the verifier of Definition 9.4 run a PCPP with proximity parameter $\delta$ and soundness error $s$ for $g(b,x)=1(f(KE_WD_W(x))=b)\wedge T_W(x)$ ($T_W(x)=1$ iff $x\in C_W$) on the reported value $\mathsf I$, the reported string $\mathsf X$ and the proof $\mathsf A$. Let $|\varphi\rangle=\sum\alpha_{o,i,x,a}|o\rangle_{\mathsf O}|i\rangle_{\mathsf I}|x\rangle_{\mathsf X}|a\rangle_{\mathsf A}$ with $\mathsf O=(\mathsf P,\mathsf W)$ be the state after the measurement procedure. If $\delta M<\eta_Wd_{q,W}$, then
--
--   $$\Pr[\text{verifier rejects}]\ \ge\ -s+\sum|\alpha_{o,i,x,a}|^2\cdot 1\big(h(x)\neq i\big).$$
--
--   Differences from the source:
--   - correction: Definition 9.4 runs Definition 7.3 with E = X′ → E = X, the reported register returned to the verifier; reason: typo: X′ is the prover's copy and is never sent; the proof of Lemma 9.5 (PDF 42) uses E = X
--   - reading: h (Definition 9.2) and the PCPP data → h(x) = f(K E_W D_W(x)) as a hypothesis; C_P = C_W, D_P = D_W, T_P(x) = 1(x ∈ C_W), circuit f ∘ K ∘ E_W; reason: Remark 9.3 and the first line of the proof
--   - generalization: C is the [DLV24] qLTC of Theorem 2.18 with the Fact 2.19 decoders (Notation 3.1) → any CodeSetup: a CSS code that is a qLTC with soundness ρ > 0, with logical bases F, G, generator matrices E_W, decoders D_W local with η_W and tester parameters ε, κ_W as listed in Notation 3.1; reason: the proof uses only these properties; the [DLV24] code with its decoders is a CodeSetup, so the statement specializes to the source
--   - encoding: the PCPP of Lemma 2.24 with proximity δ and soundness error s; the explicit input g_b → any PCPP (Definition 2.22) with these parameters; the explicit input is b; Pr[reject] = Σ|α|²·(1 − Pr_ρ[T accepts]); reason: Lemma 2.24 is excluded; only soundness is used; Born rule for the measurement of I, X, A
--   - encoding: δM < η_W d_{q,W} → the comparison in [0, ∞] (BelowEtaD); reason: d_{q,W} may be infinite; for finite d_{q,W} it is the printed inequality
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 39, PDF 42, Lemma 9.5

import Definitions.hex_4c.hex_97.Def_QIPCPQMA_Extract
import Definitions.hex_21.hex_e6.Def_QIPCPQMA_PCPP

namespace QIPCPQMA

open Classical

open Matrix

/-- arXiv:2606.09588v1, Lemma 9.5 (p. 39, PDF 42). In the setting of Section 3, let
`h(x) = f(K E_W D_W(x))` and let `T` be a PCPP with proximity `δ` and soundness error `s` for
`g(b, x) = 1(f(K E_W D_W(x)) = b) ∧ T_W(x)` (`T_W(x) = 1` iff `x ∈ C_W`), run by the verifier on
the reported value `I`, the reported string `X` and the proof `A`. Let
`|φ⟩ = ∑ α_{o,i,x,a} |o⟩_O|i⟩_I|x⟩_X|a⟩_A` (`O = (P, W)`) be the state after the measurement
procedure. If `δM < η_W d_{q,W}`, then
`Pr[verifier rejects] ≥ −s + ∑ |α_{o,i,x,a}|² 1(h(x) ≠ i)`. -/
theorem lemma_9_5 (C : CodeSetup) (W : PauliBasis) {P : Type*} [Fintype P] {la lr : ℕ}
    (f : F2Vec C.B → ZMod 2) (h : F2Vec C.M → ZMod 2)
    (hh : ∀ x, h x = f (C.K W *ᵥ (C.E W *ᵥ C.D W x)))
    (T : PCPPVerifier (ZMod 2) C.M la lr) (δ s : ℝ)
    (hT : IsPCPP T (fun b x => f (C.K W *ᵥ (C.E W *ᵥ C.D W x)) = b ∧ C.H W *ᵥ x = 0) δ s)
    (hδ : BelowEtaD (C.η W) (C.dW W) (δ * C.M))
    (α : (P × F2Vec C.M) × ZMod 2 × F2Vec C.M × F2Vec la → ℂ) (hα : nsq α = 1) :
    -s + ∑ q, ‖α q‖ ^ 2 * (if h q.2.2.1 ≠ q.2.1 then 1 else 0) ≤ pcppReject T α := by sorry

end QIPCPQMA
