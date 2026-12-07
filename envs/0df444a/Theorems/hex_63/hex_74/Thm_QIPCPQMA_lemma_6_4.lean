-- Prove2me | Theorems.hex_63.hex_74.Thm_QIPCPQMA_lemma_6_4
-- name    : QIPCPQMA.lemma_6_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:14.093479+00:00
-- url     : https://prove2.me/theorems/6374c5c0-df01-563b-a2d6-4e653d99289e
-- title:
--   Lemma 6.4 — close codewords of $C_W$ have the same logical value
-- statement:
--   In the setting of Section 3, for any $u,v\in C_W$ with $|u-v|<d_{q,W}$,
--
--   $$Ku=Kv,$$
--
--   where $K=K_W$ ($F$ for $W=X$, $G$ for $W=Z$).
--
--   Differences from the source:
--   - generalization: C is the [DLV24] qLTC of Theorem 2.18 with the Fact 2.19 decoders (Notation 3.1) → any CodeSetup: a CSS code that is a qLTC with soundness ρ > 0, with logical bases F, G, generator matrices E_W, decoders D_W local with η_W and tester parameters ε, κ_W as listed in Notation 3.1; reason: the proof uses only these properties; the [DLV24] code with its decoders is a CodeSetup, so the statement specializes to the source
--   - encoding: d_{q,W} = min of a set that is empty for a code without logical qubits → d_{q,W} ∈ ℕ ∪ {∞}, with ∞ for the empty set; reason: the conventional value; for d_{q,W} = ∞ the statement is still true
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 25, PDF 28, Lemma 6.4

import Definitions.hex_f5.hex_77.Def_QIPCPQMA_Setup

namespace QIPCPQMA

open Matrix

/-- arXiv:2606.09588v1, Lemma 6.4 (p. 25, PDF 28). In the setting of Section 3, for any
`u, v ∈ C_W` with `|u − v| < d_{q,W}`, `Ku = Kv` (`K = K_W`). -/
theorem lemma_6_4 (C : CodeSetup) (W : PauliBasis) (u v : F2Vec C.M)
    (hu : C.H W *ᵥ u = 0) (hv : C.H W *ᵥ v = 0) (huv : (hamming u v : ℕ∞) < C.dW W) :
    C.K W *ᵥ u = C.K W *ᵥ v := by sorry

end QIPCPQMA
