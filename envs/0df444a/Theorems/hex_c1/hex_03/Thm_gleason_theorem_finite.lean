-- Prove2me | Theorems.hex_c1.hex_03.Thm_gleason_theorem_finite
-- name    : gleason_theorem_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:31.802212+00:00
-- url     : https://prove2.me/theorems/c1032166-15f4-4155-91ac-aac81f2297c9
-- title:
--   gleason theorem finite: gleason theorem finite
-- statement:
--   The gleason theorem finite construction uses the gleason theorem finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/Solution.lean#L16-L24
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/Solution.lean#L16-L24

module
public import Definitions.hex_e4.hex_27.Def_GleasonFinite
public import Definitions.hex_44.hex_f6.Def_GleasonFinite_Solution
set_option autoImplicit false
@[expose] public section
public section
open LeanEval.Analysis

theorem gleason_theorem_finite {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H]
    (hdim : 3 ≤ Module.finrank ℂ H)
    (f : FrameFunction H) :
    ∃! ρ : H →L[ℂ] H,
      ContinuousLinearMap.IsPositive ρ ∧
      reTr ρ = 1 ∧
      ∀ P : H →L[ℂ] H, IsOrthProj P → f.μ P = reTr (ρ * P) := by sorry
