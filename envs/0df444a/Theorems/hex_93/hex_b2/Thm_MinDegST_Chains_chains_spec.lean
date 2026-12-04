-- Prove2me | Theorems.hex_93.hex_b2.Thm_MinDegST_Chains_chains_spec
-- name    : MinDegST.Chains.chains_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T21:43:09.377757+00:00
-- url     : https://prove2.me/theorems/93b24b11-616c-5f59-9cbe-1c557125521b
-- title:
--   Specification of the chain-extraction program
-- statement:
--   On a well-formed instance laid out in memory, the program `chains` runs within $3000(n+m)+1000$ steps, writes the chain output determined by tables satisfying `COut`, and preserves the input and the protected registers.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 16.1

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram

set_option autoImplicit false

namespace MinDegST.Chains

open MinDegST.RAM MinDegST.Enc Function

theorem chains_spec {D : Data} {H V O aE aF aM aR : ℕ} {σ : Regs} (w : CWf D)
    (h : CIn D H V O aE aF aM aR σ) (h100 : 100 ≤ H) :
    Runs V chains σ (fun t σ' => t ≤ 3000 * (D.n + D.es.length) + 1000 ∧
      (∃ reg pc ent po T ord, COut D reg pc ent po T ord ∧
        Seg σ' O (chainsOut D reg ent T ord) ∧
        σ' 61 = ((O + (chainsOut D reg ent T ord).length : ℕ) : ℤ) ∧
        (chainsOut D reg ent T ord).length ≤ 36 * D.n + 1) ∧
      (∀ a, (a < 34 ∨ (35 ≤ a ∧ a < 40) ∨ (100 ≤ a ∧ a < H)) → σ' a = σ a)) := by sorry

end MinDegST.Chains
