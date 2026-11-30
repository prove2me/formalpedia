-- Prove2me | Theorems.hex_8c.hex_3d.Thm_CentralStrQ_Supplement_lemma_5_18
-- name    : CentralStrQ.Supplement.lemma_5_18
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:23:23.986651+00:00
-- url     : https://prove2.me/theorems/8c3d8d77-a940-500a-aff5-ffeb49715431
-- title:
--   Lemma 5.18 — suffix array queries from LF queries with $\lceil\log n\rceil$ extra bits
-- statement:
--   Let $\sigma,n\in\mathbb Z_{\ge2}$ with $\sigma\le n$. For a text $T\in[0\,.\,.\,\sigma)^n$ let $\mathrm{SA}_T$ be its suffix array (Definition 3.11) and let $\mathrm{LF}_T$ be its last-to-first mapping (Definition 3.16): $\mathrm{LF}_T[i]=\mathrm{SA}^{-1}_T[\mathrm{SA}_T[i]-1]$ if $\mathrm{SA}_T[i]>1$ and $\mathrm{LF}_T[i]=\mathrm{SA}^{-1}_T[n]$ otherwise.
--
--   Suppose that there is a data structure that, for every text $T\in[0\,.\,.\,\sigma)^n$, answers LF queries on $T$ and uses at most $s$ bits of space. Then there is a data structure that, for every such text $T$, answers suffix array queries $i\mapsto\mathrm{SA}_T[i]$, $i\in[1\,.\,.\,n]$, and uses at most
--
--   $$s+\lceil\log n\rceil\ \text{bits of space}.$$
--
--   Together with the $\Omega(n\log\sigma)$-bit lower bound for suffix array queries this yields the lower bound of Theorem 5.19 for LF queries.
--
--   **Formalization Note** A data structure using at most $s$ bits is identified with its stored representation (`EncodesWithin`): a map from inputs to bit strings of length at most $s$ such that inputs with equal stored bits have equal answers to all queries $i\in[1\,.\,.\,n]$; every word-RAM index is such a map. The arrays are the published `SA`, `LF`; $\log$ is base $2$ and $\lceil\log n\rceil$ is `Nat.clog 2 n`.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 5.18, p.46 (PDF p.47)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays
import Definitions.hex_bc.hex_f3.Def_CentralStrQ_Supplement_SpaceLB

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 5.18, p.46 (PDF p.47): "Let σ, n ∈ Z≥2 satisfy σ ≤ n. Suppose that there exists a data structure D^LF_{σ,n} that, for every text T ∈ [0..σ)^n, answers LF queries (Definition 3.16) on T and uses at most s bits of space. Then there exists a data structure D^SA_{σ,n} that, for every such text T, answers suffix array queries (Definition 3.11) on T and uses at most s + ⌈log n⌉ bits of space."

**Formalization Note.** A data structure for the given inputs that uses at most `s` bits of space is read information-theoretically through the published `EncodesWithin`: a map `E` from inputs to bit strings of length at most `s` such that inputs with the same stored bits have the same answer to every query (as in the platform statements of Theorems 5.2–5.20). The queries answered are those of the problem box. The queries are `i ∈ [1..n]`, answered by the published arrays `LF` and `SA`. `⌈log n⌉` (base 2) is `Nat.clog 2 n`. -/
theorem lemma_5_18 (σ n : ℕ) (hσ : 2 ≤ σ) (hσn : σ ≤ n) (s : ℕ)
    (hD : EncodesWithin {T : List ℕ | T.length = n ∧ IsStr σ T} {i : ℕ | 1 ≤ i ∧ i ≤ n} LF s) :
    EncodesWithin {T : List ℕ | T.length = n ∧ IsStr σ T} {i : ℕ | 1 ≤ i ∧ i ≤ n}
      (fun T i => SA T i) (s + Nat.clog 2 n) := by sorry

end CentralStrQ.Supplement
