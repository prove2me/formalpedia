-- Prove2me | Theorems.hex_c3.hex_07.Thm_BPQMLDPC_lemma_16
-- name    : BPQMLDPC.lemma_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:23.08412+00:00
-- url     : https://prove2.me/theorems/c30758b7-fffe-5b31-aa1c-fd39c2c926bc
-- title:
--   Lemma 16 — the multiplication node $W^{(a)}$: symmetric, $\lambda^{(a)}_m=\lambda_{am}$, same $F$ and $P_{\rm err}$
-- statement:
--   Let $q$ be prime, $W:u\mapsto|\psi_u\rangle\langle\psi_u|$ a symmetric $q$-ary PSC with Gram first row $g$ and eigen list $\lambda$, and $a\in\mathbb F_q\setminus\{0\}$. The multiplication channel $W^{(a)}:l\mapsto|\psi_{a^{-1}l}\rangle\langle\psi_{a^{-1}l}|$ is a symmetric $q$-ary PSC with Gram first row $g^{(a)}_l=g_{a^{-1}l}$ and eigen list $\lambda^{(a)}_m=\lambda_{am}$; this list is a permutation of $\lambda$, and $F(W^{(a)})=F(W)$, $P_{\rm err}(W^{(a)})=P_{\rm err}(W)$.
--
--   Differences from the source:
--   - encoding: q prime, [q] identified with F_q → q : ℕ with `q.Prime`, symbols in `ZMod q`; reason: the paper's standing assumption (Section 2.1, p. 5); same instances
--   - encoding: λ^{(a)} is a permutation of λ → there is a permutation π of ZMod q with eigenList(G^{(a)}) m = eigenList(G) (π m) for all m; reason: literal rendering
--   - encoding: eigen list λ → the complex eigen list `eigenList (gram ψ)` of [18]; reason: for a Gram matrix it is real (Lemma 5 of [18]); the identities are the same
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Lemma 16, p. 10

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels

namespace BPQMLDPC

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

open scoped InnerProductSpace in
/-- arXiv:2609.05857v2, Lemma 16, pp. 10–11: for a symmetric q-ary PSC `W : u ↦ |ψ_u⟩⟨ψ_u|` and
`a ∈ [q] ∖ {0}`, the multiplication channel `W^{(a)} : l ↦ |ψ_{a⁻¹l}⟩⟨ψ_{a⁻¹l}|` is a symmetric
q-ary PSC with Gram first row `g^{(a)}_l = g_{a⁻¹l}` and eigen list `λ^{(a)}_m = λ_{am}`, which is a
permutation of `λ`; `F(W^{(a)}) = F(W)` and `Perr(W^{(a)}) = Perr(W)`. -/
theorem lemma_16 {q : ℕ} [NeZero q] (hq : q.Prime) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (hψ : IsSymPSC ψ) (a : ZMod q) (ha : a ≠ 0) :
    IsSymPSC (mulState ψ a) ∧
      (∀ l : ZMod q, gram (mulState ψ a) 0 l = gram ψ 0 (a⁻¹ * l)) ∧
      (∀ m : ZMod q, eigenList (gram (mulState ψ a)) m = eigenList (gram ψ) (a * m)) ∧
      (∃ π : Equiv.Perm (ZMod q),
        ∀ m : ZMod q, eigenList (gram (mulState ψ a)) m = eigenList (gram ψ) (π m)) ∧
      chanFid (pureChan (mulState ψ a)) = chanFid (pureChan ψ) ∧
      pgmErr (pureChan (mulState ψ a)) = pgmErr (pureChan ψ) := by sorry

end BPQMLDPC
