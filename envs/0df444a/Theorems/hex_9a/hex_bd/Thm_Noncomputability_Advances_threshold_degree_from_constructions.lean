-- Prove2me | Theorems.hex_9a.hex_bd.Thm_Noncomputability_Advances_threshold_degree_from_constructions
-- name    : Noncomputability.Advances.threshold_degree_from_constructions
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:16:16.450886+00:00
-- url     : https://prove2.me/theorems/9abd7ae1-7c54-568f-8d29-f6be0a55bc1c
-- title:
--   Strict threshold degrees from the three channel constructions
-- statement:
--   Assume two uniform constructions. First, a program is mapped computably to a finite permutation test whose value is one exactly when the program halts on zero. Second, a computably described family of such tests has a computable real rational channel simulation. Its minimum output entropy per use tracks the rejection probability times a growing scale, up to a baseline approximable within one bit and bounded errors uniform in the blocklength. The upper estimate is available at every stage and the converse for every sufficiently large stage of each test.
--
--   Assume also the sharing construction. It transforms tensor powers of a computably described channel into real rational channels whose coherent and Holevo rates at every length lie within a prescribed positive tolerance of a computable offset minus the source minimum output entropy per use. The logarithm of the larger dimension grows at most quadratically in the repetition count for each fixed source.
--
--   **Conclusion**
--
--   The input gives the dimensions and exact real rational entries of the unnormalized Choi matrix of a finite-dimensional channel $N$. For $n\ge1$, write $q_n,p_n,c_n$ for the optimized coherent, private and Holevo information per use, in bits, allowing arbitrary joint inputs across all $n$ uses. Their suprema over $n$ define the quantum, private and classical capacities $Q,P,C$. Write $h_\infty$ for the infimum over $n$ of the minimum output entropy per use.
--
--   Each of the following four strict comparisons, with rational threshold $r$ included in the input, is computably enumerable on valid descriptions and has Turing degree $\mathbf 0'$ there.
--
--   $$
--   r<Q(N),\qquad r<P(N),\qquad r<C(N),\qquad h_\infty(N)<r.
--   $$
--
--   For each comparison there is a computable list of queries associated with a given program. The program fails to halt on input zero exactly when some query has a negative answer. For any prescribed rational $\delta>0$, all capacity queries satisfy $c_n-q_n\le\delta$ at every positive length.
--
--   This gives hardness using strict comparisons alone, with equality counted as a negative answer.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section I, lines 178–204. The threshold varies with the input. This is the reduction with the construction hypotheses explicit.

import Definitions.hex_66.hex_80.Def_NCInterfaces
import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability Noncomputability.Advances

theorem Noncomputability.Advances.threshold_degree_from_constructions
    (tests : HardTests) (entropy : EntropyConstruction) (share : SharingConstruction)
    (δ : ℚ) (hd : 0 < δ) :
    CutDegree (fun T r => r < T.Q) (CloseRates δ) ∧
    CutDegree (fun T r => r < T.P) (CloseRates δ) ∧
    CutDegree (fun T r => r < T.C) (CloseRates δ) ∧
    CutDegree (fun T r => T.hInf < r) AllChannels := by sorry
