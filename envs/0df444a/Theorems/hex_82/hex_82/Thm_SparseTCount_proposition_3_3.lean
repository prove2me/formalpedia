-- Prove2me | Theorems.hex_82.hex_82.Thm_SparseTCount_proposition_3_3
-- name    : SparseTCount.proposition_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:36.16387+00:00
-- url     : https://prove2.me/theorems/8282ab7b-32fb-5120-afe4-d20ebef21263
-- title:
--   Proposition 3.3 — off the support, the promised construction outputs some $d_y$ ($y\in S$) or $0^m$
-- statement:
--   Let $d$ be a data vector with support $S$ and message length $m$, and let $h_0,\dots,h_{L-1}$ be linear hashes whose levels resolve $S$ ($S_L=\varnothing$). Run Algorithm 3.2 on the basis input $|x\rangle_I|0^m\rangle_O$ with all work registers clean and $A_0=1$. For every address $x$ the result is $|x\rangle_I|v\rangle_O$ with every work register restored, where
--
--   1. $v=d_x$ if $x\in S$;
--   2. if $x\notin S$, either $v=d_y$ for some $y\in S$, or $v=0^m$.
--
--   This is what lets Theorem 3.2 turn the promised construction into an exact sparse QROM with one equality test.
--
--   Differences from the source:
--   - generalization: the promised sparse QROM construction of Algorithm 3.2 (with the hashes selected as in the proof of Theorem 3.1) → every family of linear hashes h_0, …, h_{L−1} with arbitrary output lengths whose levels satisfy S_L = ∅; reason: the proof uses only S_L = ∅ and the bucket structure; the paper's hashes are one such family, so the statement specializes to the source's
--   - reading: 'its output is of the form |x⟩|0^m⟩ ↦ |x⟩|d_y⟩' → the exact action of Algorithm 3.2 on the classical register contents, with the output register holding v and every other register returned to its initial value; reason: Algorithm 3.2 is a reversible classical circuit whose steps 'extend to unitaries' from their basis-state action (p. 16); 'output |x⟩|v⟩' includes the clean work registers
--   - encoding: registers I, O, T, A_0, …, A_L and C_i, H_i (Algorithm 3.2) → a record of register contents with one hash register per level; every step an XOR update; reason: the register list of Algorithm 3.2; reusing one hash register (p. 19) does not change the action
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Proposition 3.3, p. 19

import Mathlib
import Definitions.hex_eb.hex_82.Def_SparseTCount_MultilevelHash

namespace SparseTCount

open QAlgorithms

/-- Proposition 3.3 (arXiv:2607.28260v2, p. 19). Let `d` be a data vector with support `S` and
message length `m`, and let `h_0, …, h_{L-1}` be linear hashes whose multilevel construction
resolves `S` (`S_L = ∅`). On every address `x`, Algorithm 3.2 maps `|x⟩|0^m⟩` (all work registers
clean, `A_0 = 1`) to `|x⟩|v⟩` with every work register restored, where `v = d_x` if `x ∈ S`, and,
if `x ∉ S`, either `v = 0^m` or `v = d_y` for some `y ∈ S`. -/
theorem proposition_3_3 {n m : ℕ} (S : Finset (Qubits n)) (d : DataVec n m) (hS : supp d = S)
    {L : ℕ} (H : HashLevels n L) (hL : H.lev S L = ∅) (x : Qubits n) :
    ∃ v : Qubits m,
      H.alg32 S d (H.initState (m := m) x) = { H.initState (m := m) x with O := v } ∧
      (x ∈ S → v = d x) ∧ (x ∉ S → v = zeros m ∨ ∃ y ∈ S, v = d y) := by sorry

end SparseTCount
