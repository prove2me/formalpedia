-- Prove2me | Theorems.hex_6f.hex_e6.Thm_FranklKupavskii2022_EMC_emcMax_attained_initial
-- name    : FranklKupavskii2022.EMC.emcMax_attained_initial
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:21.810501+00:00
-- url     : https://prove2.me/theorems/6fe6fb2b-f54a-5dc2-8890-dd5be9551d88
-- title:
--   The Erdős matching function is attained by an initial family
-- statement:
--   For all integers $n,k,s$ there is an initial family $\mathcal F\subseteq\binom{[n]}k$ with $\nu(\mathcal F)\le s$ and
--   $$|\mathcal F|=m(n,k,s).$$
--
--   The maximum defining $m(n,k,s)$ is attained, and by the shifting Lemma 3 an extremal family can be replaced by an initial one of the same size and no larger matching number. This is the reduction to initial families used throughout the proof of Theorem 14.
--
--   **Formalization Note.** $m(n,k,s)$ is `emcMax n k s`; "initial" is `IsInitial n k`.
-- source:
--   Frankl–Kupavskii, The Erdős Matching Conjecture and concentration inequalities, arXiv:1806.08855v3, Lemma 3 (p. 3) and the definition of m(n,k,s) (p. 1)

import Mathlib
import Definitions.hex_89.hex_78.Def_FranklKupavskii2022_EMC_emcMax
import Definitions.hex_4a.hex_47.Def_FranklKupavskii2022_EMC_IsInitial

namespace FranklKupavskii2022.EMC

theorem emcMax_attained_initial (n k s : ℕ) :
    ∃ F : Finset (Finset ℕ), F ⊆ (Finset.Icc 1 n).powersetCard k ∧ IsInitial n k F ∧
      matchingNumber F ≤ s ∧ F.card = emcMax n k s := by sorry

end FranklKupavskii2022.EMC
