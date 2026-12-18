-- Prove2me | Theorems.hex_d3.hex_cf.Thm_OracleDistill_lemma_25
-- name    : OracleDistill.lemma_25
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:46:44.573285+00:00
-- url     : https://prove2.me/theorems/d3cfe5b6-5fae-58a9-abca-f3bac83e4952
-- title:
--   Lemma 25 — EOC ⇔ Krawtchouk moment conditions for symmetric states
-- statement:
--   (Error orthogonality as Krawtchouk moments; arXiv:2609.31596v1, Lemma 25, p. 64). A permutation-symmetric state `|ψ⟩` on `n` qubits (possibly entangled with additional registers) satisfies the EOC (A2) if and only if `∑_{w=0}^n p_w K_k(w) = δ_{k,0}`, `k = 0, 1, …, 2r` (D3), where `p_w = ⟨ψ|Π_w|ψ⟩` is the weight distribution. (`ψ` is a unit vector on `Bits n × E`.)
--
--   Differences from the source:
--   - encoding: permutation-symmetric state possibly entangled with additional registers → unit vector ψ on Bits n × E invariant under qubit permutations; EOC with Z^aZ^b ⊗ I_E; reason: same instances
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 25, p. 64

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 25** (Error orthogonality as Krawtchouk moments; arXiv:2609.31596v1, Lemma 25, p. 64). A
permutation-symmetric state `|ψ⟩` on `n` qubits (possibly entangled with additional registers)
satisfies the EOC (A2) if and only if `∑_{w=0}^n p_w K_k(w) = δ_{k,0}`, `k = 0, 1, …, 2r` (D3), where
`p_w = ⟨ψ|Π_w|ψ⟩` is the weight distribution. (`ψ` is a unit vector on `Bits n × E`.) -/
theorem lemma_25 {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (ψ : Bits n × E → ℂ)
    (hψ : IsUnitVec ψ) (hsym : PermSymmetric ψ) (r : ℕ) :
    EOCext ψ r ↔ ∀ k ≤ 2 * r,
      ∑ w ∈ Finset.range (n + 1), weightDist ψ w * kraw n k w = if k = 0 then 1 else 0 := by sorry

end OracleDistill
