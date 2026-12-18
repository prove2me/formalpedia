-- Prove2me | Theorems.hex_64.hex_d4.Thm_DepthOneCSS_converse
-- name    : DepthOneCSS.converse
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:32.784506+00:00
-- url     : https://prove2.me/theorems/64d4679e-e574-5d4a-a832-8bba9d3e4276
-- title:
--   Converse — every CSS code with a physical parity layer is a coupled code and the layer is $D_\oplus$ of a logical seed gate
-- statement:
--   Let $Q$ be a positive CSS code on qubits $\iota$, $F_i$ ($i\in\sigma$) sets of qubits, each with a qubit $c(i)$ in no other set, and $f$ a phase function. If the diagonal layer with phase $e^{if(\text{parities of the }F_i)}$ preserves $Q$, then, with the qubits $c(i)$ as seed qubits and the other qubits as kernel, there are $M$, $N$ and positive CSS codes $S$, $K$ such that the sets $F_i$ are the sets of the coupling, $Q=U_MV_N(S\otimes K)$, the seed gate $D=\mathrm{diag}(e^{if})$ preserves $S$, the layer is its parity layer $D_\oplus$ with $D_\oplus W=W(D\otimes I)$, and the layer is Clifford exactly when $D$ is (so a non-Clifford layer comes from a non-Clifford seed gate). The same holds for a layer diagonal in the X basis whose phase depends only on the X-basis parities of the sets, with the coupling CNOTs running from each seed qubit onto its kernel qubits (the Hadamard-conjugate circuit $(s,u)\mapsto E^{-T}(s,u)$) and an X-diagonal seed gate.
--
--   Differences from the source:
--   - encoding: positive CSS code CSS(S_X, S_Z) with commuting stabilizers → CSSCode (a pair of subspaces of 𝔽₂^qubits) with the hypothesis IsValid (S_X ⊆ S_Z^⊥); qubits are arbitrary finite types (seed σ, kernel κ, coupled code σ ⊕ κ); reason: standing assumption of Sec. IV A; labels 1..m, q are a naming choice
--   - reading: 'arises as a coupled code', 'non-Clifford if the layer is' → ∃ relabelling e (c(i) ↦ seed qubit i), M, N, valid S, K with codeSpace(Q) = W(S ⊗ K), F_i = set F_i of the coupling, layer = D⊕, and layer Clifford ↔ D Clifford; reason: Clifford-ness is invariant under conjugation by the CNOT circuit W, which gives 'non-Clifford if the layer is'
--   - encoding: coupling CNOTs from each seed qubit onto its kernel qubits (X-basis case) → opWrev M N = basis permutation (s,u) ↦ E^{-T}(s,u) = H^{⊗n} W H^{⊗n}; reason: Hadamard conjugation reverses every CNOT (p. 19)
-- source:
--   arXiv:2610.06730v1, Converse (Section IV, PDF 5), p. 5

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_5a.hex_79.Def_DepthOneCSS_Clifford

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Converse (Sec. IV, p. 5; Appendix A 7, pp. 18-19). Every CSS code with a diagonal logical
layer acting only on the parities of some sets of qubits `F_i`, each with a qubit `c(i)` lying in
no other set, arises as a coupled code: with seed qubits `c(i)` and the other qubits as kernel,
`Q = U_M V_N (CSS(S_X,S_Z) ⊗ CSS(K_X,K_Z))` where the `F_i` are the sets of the coupling, and the
layer is the parity layer `D⊕` of a logical seed gate `D` (`D⊕ W = W(D ⊗ I)`), Clifford exactly
when the layer is (so non-Clifford if the layer is). By Hadamard conjugation the same holds for a
layer diagonal in the X basis whose phase depends only on the X-basis parities of the sets, with
the coupling CNOTs running from each seed qubit onto its kernel qubits. -/
theorem converse {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (Q : CSSCode ι) (hQ : Q.IsValid) (F : σ → Finset ι) (c : σ → ι)
    (hc : ∀ i, c i ∈ F i ∧ ∀ j, j ≠ i → c i ∉ F j) (f : BVec σ → ℝ) :
    (PreservesCode Q (diagPhase fun x => f fun i => parity (F i) x) →
      ∃ e : ι ≃ σ ⊕ {j : ι // j ∉ Set.range c}, (∀ i, e (c i) = Sum.inl i) ∧
      ∃ (M : Matrix σ {j : ι // j ∉ Set.range c} (ZMod 2))
        (N : Matrix {j : ι // j ∉ Set.range c} σ (ZMod 2))
        (S : CSSCode σ) (K : CSSCode {j : ι // j ∉ Set.range c}),
        S.IsValid ∧ K.IsValid ∧ (∀ i, (F i).map e.toEmbedding = setF M i) ∧
        codeSpace (Q.reindex e) = coupledSpace S K M N ∧
        PreservesCode S (diagPhase f) ∧
        reindexOp e (diagPhase fun x => f fun i => parity (F i) x) = parityLayer M f ∧
        parityLayer M f * opW M N = opW M N * onLeft (diagPhase f) ∧
        (IsCliffordOp (diagPhase fun x => f fun i => parity (F i) x) ↔
          IsCliffordOp (diagPhase f))) ∧
    (PreservesCode Q (xDiagPhase fun x => f fun i => parity (F i) x) →
      ∃ e : ι ≃ σ ⊕ {j : ι // j ∉ Set.range c}, (∀ i, e (c i) = Sum.inl i) ∧
      ∃ (M : Matrix σ {j : ι // j ∉ Set.range c} (ZMod 2))
        (N : Matrix {j : ι // j ∉ Set.range c} σ (ZMod 2))
        (S : CSSCode σ) (K : CSSCode {j : ι // j ∉ Set.range c}),
        S.IsValid ∧ K.IsValid ∧ (∀ i, (F i).map e.toEmbedding = setF M i) ∧
        codeSpace (Q.reindex e) = (codeSpace (S.prod K)).map (opWrev M N).mulVecLin ∧
        PreservesCode S (xDiagPhase f) ∧
        reindexOp e (xDiagPhase fun x => f fun i => parity (F i) x) =
          xDiagPhase (fun x => f (parities M x)) ∧
        (IsCliffordOp (xDiagPhase fun x => f fun i => parity (F i) x) ↔
          IsCliffordOp (xDiagPhase f))) := by sorry

end DepthOneCSS
