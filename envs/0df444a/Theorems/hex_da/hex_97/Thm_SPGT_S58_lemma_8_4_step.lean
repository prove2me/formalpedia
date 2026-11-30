-- Prove2me | Theorems.hex_da.hex_97.Thm_SPGT_S58_lemma_8_4_step
-- name    : SPGT.S58.lemma_8_4_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:47:52.628432+00:00
-- url     : https://prove2.me/theorems/da977cb9-9159-5c6d-90fa-854771053b20
-- title:
--   CRST 8.4: the fork-number step
-- statement:
--   Let $G$ be a Berge graph, $J$ a 3-connected graph and $(S,N)$ a $J$-strip system in $G$, nondegenerate if $J=K_4$. Let $y\in V(G)\setminus V(S,N)$ and let $X$ be its set of neighbours. Let $(R_{ij})$ and $(R'_{ij})$ be two choices of rungs that differ only on one edge of $J$, such that $X$ saturates the line graph $L(H)$ formed by the first but does not saturate the line graph $L(H')$ formed by the second.
--
--   Then $J=K_4$, or some $J$-enlargement has a nondegenerate appearance in $G$, or $J=K_4$ and some appearance of $J$ in $G$ is overshadowed.
--
--   This is the fork-number argument in the proof of CRST 8.4. Applying 5.7 to $H'$ and $X$, either $G[V(L(H'))\cup\{y\}]$ is an appearance of a $J$-enlargement, or the fork number of $(R'_{ij})$ is at most $2$. In the second case, since fork numbers of choices differing on one edge differ by at most $2$, $|V(J)|=4$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, Section 8, p. 100, proof of 8.4, second paragraph (fork numbers, application of 5.7 and 8.3)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_8_4_step {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N)
    (hnd : IsK4Graph J → IsNondegenerateSS J G S N) (y : V) (hy : y ∉ ssVerts J S)
    (R₁ R₂ : W → W → List V) (hR₁ : IsChoiceOfRungs J G S N R₁) (hR₂ : IsChoiceOfRungs J G S N R₂)
    (hsat₁ : Saturates J (appS R₁) (appN J R₁) {x | G.Adj y x})
    (hsat₂ : ¬ Saturates J (appS R₂) (appN J R₂) {x | G.Adj y x})
    (hdiff : ∃ a b, J.Adj a b ∧ ∀ u v, J.Adj u v → s(u, v) ≠ s(a, b) → R₁ u v = R₂ u v) :
    IsK4Graph J ∨ EnlargementAppearsNondeg J G ∨ (IsK4Graph J ∧ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R') := by sorry

end SPGT.S58
