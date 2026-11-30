-- Prove2me | Theorems.hex_ac.hex_5c.Thm_SPGT_S58_choice_flip_e
-- name    : SPGT.S58.choice_flip_e
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:55:02.588572+00:00
-- url     : https://prove2.me/theorems/ac5c07e6-7080-5017-94f5-0e4a26b1b264
-- title:
--   Two choices of rungs differing on one edge across a property change
-- statement:
--   Let $(S,N)$ be a $J$-strip system in a graph $G$, where $J$ has at least one edge, and let $\mathcal Q$ be any property of choices of rungs. If some choice of rungs has property $\mathcal Q$ and some choice of rungs does not, then there are two choices of rungs $(R_{ij})$ and $(R'_{ij})$ that agree on every edge of $J$ except one, such that $(R_{ij})$ has $\mathcal Q$ and $(R'_{ij})$ does not.
--
--   This is the interpolation step of the proof of CRST 8.4: changing one rung at a time leads from one choice to the other.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, Section 8, p. 100, proof of 8.4 ("there are two choices of rungs ..., so that the first is saturated and the second is not, differing only on one edge of J")

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem choice_flip_e {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (S : W → W → Set V) (N : W → Set V) (Q : (W → W → List V) → Prop)
    (R R' : W → W → List V) (hR : IsChoiceOfRungs J G S N R) (hR' : IsChoiceOfRungs J G S N R')
    (hE : ∃ a b, J.Adj a b) (hQ : Q R) (hQ' : ¬ Q R') :
    ∃ R₁ R₂ : W → W → List V, IsChoiceOfRungs J G S N R₁ ∧ IsChoiceOfRungs J G S N R₂ ∧
      Q R₁ ∧ ¬ Q R₂ ∧ ∃ a b, J.Adj a b ∧ ∀ u v, J.Adj u v → s(u, v) ≠ s(a, b) → R₁ u v = R₂ u v := by sorry

end SPGT.S58
