-- Prove2me | Theorems.hex_a2.hex_b7.Thm_UnitSubrectangle_mem_unitSubrectangle
-- name    : UnitSubrectangle.mem_unitSubrectangle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:09:31.537138+00:00
-- url     : https://prove2.me/theorems/a2b772d0-2896-59cd-977e-42ab233cc909
-- title:
--   Unit Subrectangle: mem unit Subrectangle
-- statement:
--   The Unit Subrectangle construction uses the mem unit Subrectangle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/cover_lemma.lean#L125-L129
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/cover_lemma.lean#L125-L129

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UnitInterval
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
set_option autoImplicit true
universe u
open scoped unitInterval
open UnitSubrectangle
open Set

theorem UnitSubrectangle.mem_unitSubrectangle {t₀ t₁ : ℝ} {n m i j : ℕ} (hi : i < n.succ) (hj : j < m.succ)
  (ht₀ : t₀ ∈ Icc ((i : ℝ)/↑(n.succ)) (↑(i+1)/↑(n.succ))) (ht₁ : t₁ ∈ Icc ((j : ℝ)/↑(m.succ)) (↑(j+1)/↑(m.succ))) :
    ((⟨t₀, UnitIntervalSub.mem_I_of_mem_interval hi ht₀⟩ : I),
      (⟨t₁, UnitIntervalSub.mem_I_of_mem_interval hj ht₁⟩ : I)) ∈ UnitSubrectangle hi hj := by sorry
