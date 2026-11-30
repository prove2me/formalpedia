-- Prove2me | Theorems.hex_cf.hex_ae.Thm_ChenCapacityTerminals_Exact_Sched_reversal_structure
-- name    : ChenCapacityTerminals.Exact.Sched.reversal_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:36:43.06913+00:00
-- url     : https://prove2.me/theorems/cfae6e4d-6e42-59ae-8f6d-f228aad80b9b
-- title:
--   Reversal is an involution preserving validity and sizes, and complements global minimum cuts
-- statement:
--   This collects the structural facts behind running the algorithm on the reversal at the end of Section 4 of the source: "For a global cut, run the rooted algorithm on $G$ and $G^{\mathrm{rev}}$ with the same arbitrary root. ... Reversing the second result back and taking the cheaper candidate gives a global minimum cut." It also records that the reversed run has exactly the same resource budget.
--
--   Let $G$ be a directed multigraph on $V$ with arc records $e_i=(\mathrm{tl}_i,\mathrm{hd}_i,c_i)$, and let $G^{\mathrm{rev}}$ have the records $(\mathrm{hd}_i,\mathrm{tl}_i,c_i)$ in the same order. Then:
--   1. $(G^{\mathrm{rev}})^{\mathrm{rev}}=G$;
--   2. $G^{\mathrm{rev}}$ is valid if and only if $G$ is;
--   3. $G^{\mathrm{rev}}$ has the same size $|V|+m$ and, for all $n,M$, the same normalized size $|V|+(n/M)m$ as $G$;
--   4. if $G$ is valid, then for every $X\subseteq V$:
--   $$
--   X\ \text{is a global minimum cut of}\ G^{\mathrm{rev}}\iff V\setminus X\ \text{is a global minimum cut of}\ G .
--   $$
--
--   **Formalization Note.** $G^{\mathrm{rev}}$ is `reverseNetwork G`, the size is `Network.size`, the normalized size is `normalizedSize`, and global optimality is `OptimalGlobal`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, after the proof of Theorem 1.1: 'run the rooted algorithm on G and G^rev with the same arbitrary root ... Reversing the second result back and taking the cheaper candidate gives a global minimum cut.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Sched

theorem reversal_structure (G : Network) :
    -- reversing twice gives back the same arc records in the same order
    reverseNetwork (reverseNetwork G) = G ∧
    -- reversal preserves validity, size and normalized size
    ((reverseNetwork G).Valid ↔ G.Valid) ∧
    (reverseNetwork G).size = G.size ∧
    (∀ n M : ℕ, normalizedSize n M (reverseNetwork G) = normalizedSize n M G) ∧
    -- complementation is a bijection between global minimum cuts of G^rev and of G
    (G.Valid → ∀ X ⊆ G.vertices,
      (OptimalGlobal (reverseNetwork G) X ↔ OptimalGlobal G (G.vertices \ X))) := by sorry

end ChenCapacityTerminals.Exact.Sched
