-- Prove2me | Theorems.hex_62.hex_d2.Thm_QIPCPQMA_lemma_6_6
-- name    : QIPCPQMA.lemma_6_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:22.173402+00:00
-- url     : https://prove2.me/theorems/62d2cd49-f1cc-5d10-8a3a-838c0a2cc91a
-- title:
--   Lemma 6.6 — $W''$ equals $W'$ on low-weight corruptions (corrected: notation $W''_{\tilde f}\to W''_{f}$)
-- statement:
--   In the setting of Section 3, let
--
--   $$|\beta\rangle=\sum_{(a,b)\in\mathcal S}1\big(\mathrm{wt}_{cent}(X(a)Z(b))<\eta_qd_q\big)\,\alpha_{a,b}X(a)Z(b)|\eta_{a,b}\rangle$$
--
--   be a state, the $|\eta_{a,b}\rangle$ codewords. Then for every Boolean function $f:\mathbb F_2^{B_q}\to\mathbb F_2$,
--
--   $$W''_{f,W}|\beta\rangle=W'_{f,W}|\beta\rangle.$$
--
--   Evaluating a logical observable through the full decoding map $D_q$ ($W'$) and through the classical decoder $D_W$ applied to basis-$W$ outcomes ($W''$) therefore agree on states whose errors are below the decoding radius.
--
--   Differences from the source:
--   - generalization: C is the [DLV24] qLTC of Theorem 2.18 with the Fact 2.19 decoders (Notation 3.1) → any CodeSetup: a CSS code that is a qLTC with soundness ρ > 0, with logical bases F, G, generator matrices E_W, decoders D_W local with η_W and tester parameters ε, κ_W as listed in Notation 3.1; reason: the proof uses only these properties; the [DLV24] code with its decoders is a CodeSetup, so the statement specializes to the source
--   - correction: W''_{f̃,W} (Lemmas 6.6, 6.8) → W''_{f,W} of Notation 3.4, which applies f̃(x) = f(K E_W x) once; reason: notation: Notation 3.4 (PDF 22) builds f̃ from f, and f̃ has domain F_2^{B_W}, not F_2^{B_q}; the proof (PDF 30) evaluates f(K E_W D_W(·))
--   - encoding: operators act on the register T of B_W qubits initialized to |0⟩ (Notation 3.4, eq. (3)) → T is kept implicit: on T = |0⟩ the operator is the diagonal phase (−1)^{f(K E_W D_W(·))} in the basis S_W|w⟩; reason: T starts in |0⟩ and is returned to |0⟩, so the action on the other registers and every norm are unchanged
--   - encoding: D_q is called a unitary (Remark 2.16) → D_q is the isometry of Definition 2.15 into L ⊗ (syndrome register of c_Z + c_X qubits); W'_{f,W} = D_q^† (W_f)_L D_q; reason: the syndrome register has c_X + c_Z ≥ M − B_q qubits, so D_q is unitary only for independent check rows; W' is the same operator either way
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 26, PDF 29, Lemma 6.6

import Definitions.hex_f5.hex_77.Def_QIPCPQMA_Setup

namespace QIPCPQMA

open Classical

open Matrix

/-- arXiv:2606.09588v1, Lemma 6.6 (p. 26, PDF 29). In the setting of Section 3, let
`β = ∑_{(a,b)∈𝒮} 1(wt_cent(X(a)Z(b)) < η_q d_q) α_{a,b} X(a)Z(b)|η_{a,b}⟩` be a state, the
`|η_{a,b}⟩` codewords. Then for every Boolean function `f : 𝔽₂^{B_q} → 𝔽₂`,
`W''_{f,W} β = W'_{f,W} β` (the paper writes `W''_{f̃,W}`; `W''_{f,W}` of Notation 3.4 already
applies `f̃ = f ∘ K E_W`). -/
theorem lemma_6_6 (C : CodeSetup) (W : PauliBasis) (α : F2Vec C.M × F2Vec C.M → ℂ)
    (η : F2Vec C.M × F2Vec C.M → QVec C.M)
    (hη : ∀ ab ∈ repSet C.HX C.HZ, InCode C.HX C.HZ (η ab)) (β : QVec C.M)
    (hβdef : β = ∑ ab ∈ repSet C.HX C.HZ,
      if BelowEtaD C.ηq C.dq (wtCent C.HX C.HZ ab.1 ab.2) then
        α ab • ((pauliX ab.1 * pauliZ ab.2) *ᵥ η ab) else 0)
    (hβ : nsq β = 1) (f : F2Vec C.B → ZMod 2) :
    C.obsWDoublePrime W f *ᵥ β = obsWPrime C.HX C.HZ C.G W f *ᵥ β := by sorry

end QIPCPQMA
