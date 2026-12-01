-- Prove2me | Theorems.hex_93.hex_96.Thm_GreedyUniformity_greedyLawEqUniform_iff_on_maximal
-- name    : GreedyUniformity.greedyLawEqUniform_iff_on_maximal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:50:41.371207+00:00
-- url     : https://prove2.me/theorems/93966d70-72d4-5354-9240-fc32e616bca3
-- title:
--   Greedy Uniformity: greedy Law Eq Uniform iff on maximal
-- statement:
--   The Greedy Uniformity construction uses the greedy Law Eq Uniform iff on maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L359-L371
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L359-L371

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.greedyLawEqUniform_iff_on_maximal (G : SimpleGraph V) :
    GreedyLawEqUniform G ↔
      ∀ I : Finset V, IsMaximalIndependent G I →
        greedyProb G I =
          1 / ((maximalIndependentSets G).card : ℚ) := by sorry
