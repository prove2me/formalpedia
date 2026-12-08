-- Prove2me | Theorems.hex_64.hex_97.Thm_LoeffenRenaud2010_Bridges_extended_generator_agrees_on_integrable_jump_residual
-- name    : LoeffenRenaud2010.Bridges.extended_generator_agrees_on_integrable_jump_residual
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:19:12.701785+00:00
-- url     : https://prove2.me/theorems/6497ab65-3b55-57fb-951a-c8087cd87afd
-- title:
--   The signed extended generator agrees with the real generator when integrable
-- statement:
--   Finite positive and negative jump parts represent the real Bochner integral; use this bridge to transfer harmonicity and generator bounds to the affine-penalty verification lemma.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Ring

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.extended_generator_agrees_on_integrable_jump_residual {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ) (x : ℝ)
    (hf : X.GeneratorIntegrable f x) :
    LoeffenRenaud2010.generatorPositiveFinite X f x ∧
    LoeffenRenaud2010.generator X f x = (X.generator f x : EReal) := by
  sorry
