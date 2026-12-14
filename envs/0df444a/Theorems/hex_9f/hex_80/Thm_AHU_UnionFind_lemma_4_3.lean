-- Prove2me | Theorems.hex_9f.hex_80.Thm_AHU_UnionFind_lemma_4_3
-- name    : AHU.UnionFind.lemma_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:56:23.24666+00:00
-- url     : https://prove2.me/theorems/9f808967-0221-51a3-91dd-f182cfe25cbb
-- title:
--   Lemma 4.3 — at any time during the execution of σ, a proper descendant has smaller rank
-- statement:
--   Let $\sigma=\sigma_1\sigma_2$ be a sequence of UNION and FIND instructions on $n$ elements, let $s$ be the state reached by Algorithm 4.3 (tie-breaking tie) after executing the prefix $\sigma_1$, and let ranks be taken in the forest of the UNIONs of $\sigma$ executed with the same tie-breaking. If $w$ is a proper descendant of $v$ in $s$, then $\mathrm{rank}(w)<\mathrm{rank}(v)$.
--
--   Differences from the source:
--   - encoding: at some time during the execution of σ → the state after a prefix σ₁ of σ = σ₁ ++ σ₂; reason: the times of the execution are the states between instructions
--   - generalization: σ executed by Algorithm 4.3 → the prefix σ₁ is executed and σ′ (the UNIONs of σ₁ ++ σ₂) is executable; σ₂ need not be executable after σ₁; reason: every executable σ satisfies these hypotheses
--   - reading: rank: execute σ′ (σ without its FINDs) and take heights in the resulting forest → σ′ is executed with the same tie-breaking tie as σ (the m-th UNION of σ′ is the m-th UNION of σ); reason: with independent tie choices Lemma 4.3 fails (two singletons tie, σ links 1 under 2, σ′ links 2 under 1); the proof of Lemma 4.3 identifies the two forests' links
--   - generalization: Algorithm 4.3's tie rule (the 'wlg' of Fig. 4.19, i.e. the root of set i becomes the son at a tie) → every tie-breaking function tie : ℕ → Bool, the m-th UNION using tie m at a tie; reason: the printed rule is tie ≡ true; ties are 'broken arbitrarily' (p. 130), so every rule is covered
--   - encoding: elements and set names 1, …, n → Fin n (i ↦ i − 1); vertex v_i of the forest is element i; reason: 0-based indices; ELEMENT[i] = v_i is the identity because there are no INSERTs
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 4.3, p. 134

import Mathlib
import Definitions.hex_93.hex_e7.Def_AHU_UnionFind_Forest
import Definitions.hex_95.hex_e3.Def_AHU_UnionFind_Algorithm43
import Definitions.hex_9f.hex_dc.Def_AHU_UnionFind_Rank

namespace AHU.UnionFind

/-- **Lemma 4.3 (AHU 1974, p. 134).** If at some time during the execution of σ, `w` is a proper
descendant of `v`, then the rank of `w` is less than the rank of `v`.

A time during the execution of `σ = σ₁ ++ σ₂` is the state `s` reached by Algorithm 4.3 after the
prefix `σ₁`; ranks are taken in the forest `s'` of σ′ (the UNIONs of `σ`), with the same
tie-breaking `tie`. -/
theorem lemma_4_3 {n : ℕ} (tie : ℕ → Bool) (σ₁ σ₂ : List (Instr n)) (cost₁ : ℕ) (s s' : State n)
    (hrun : Run tie 0 (init n) σ₁ cost₁ s) (hs' : IsRankForest tie (σ₁ ++ σ₂) s')
    (w v : Fin n) (hwv : IsProperDesc s.father w v) :
    rank s' w < rank s' v := by sorry

end AHU.UnionFind
