-- Prove2me | Theorems.hex_68.hex_63.Thm_DecCosetMoE_lemma_14
-- name    : DecCosetMoE.lemma_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:59:11.203029+00:00
-- url     : https://prove2.me/theorems/68638343-4ad1-5054-bd9b-706654e91169
-- title:
--   Lemma 14 (Correctness of the §9.1 SDE scheme)
-- statement:
--   The SDE construction of §9.1 is perfectly correct: for every perfectly correct obfuscator, every message length $m(\lambda)$ and every valid choice of the membership and ciphertext programs, decryption of an honest encryption of any $m\in\{0,1\}^{m(\lambda)}$ under an honest key returns $m$ with probability one.
--
--   Differences from the source:
--   - generalization: the canonical circuits P_{A+s} (and P_{m,r}, Q_0, Q_1) → any deterministic polynomial-time circuit construction with that functionality and a size depending only on λ (and the hard-coded circuits' sizes); reason: the paper fixes no circuit; the canonical one is an instance
--   - encoding: classical circuits and their descriptions → the published Boolean circuits PPADSIS.SubexpSIS.Circuit with their injective encoding; subspaces given to algorithms by their reduced row echelon basis; reason: no instance changes
--   - generalization: post-quantum secure iO → any perfectly correct obfuscator (security is not needed); reason: correctness uses only iO correctness
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Lemma 14, p. 79

import Mathlib
import Definitions.hex_df.hex_a4.Def_DecCosetMoE_SDEConstr

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Lemma 14** (arXiv:2608.18841v2, Lemma 14, p. 79). The SDE construction of §9.1 is perfectly
correct (for every perfectly correct obfuscator, every message length and every valid choice of the
membership and ciphertext programs). -/
theorem lemma_14 (O : Obfuscator) (hO : ObfCorrect O) (msgLen : ℕ → ℕ) (mem : MemBuilder)
    (sz : ℕ → ℕ) (cb : CtBuilder) (hmem : mem.Valid sz) (hcb : cb.Valid msgLen) :
    (sdeConstr O msgLen mem cb).PerfectlyCorrect := by sorry

end DecCosetMoE
