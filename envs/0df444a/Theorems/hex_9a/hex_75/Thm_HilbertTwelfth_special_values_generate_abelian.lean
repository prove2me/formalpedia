-- Prove2me | Theorems.hex_9a.hex_75.Thm_HilbertTwelfth_special_values_generate_abelian
-- name    : HilbertTwelfth.special_values_generate_abelian
-- status  : Open
-- author  : @LG
-- created : 2026-12-15T17:03:29.504937+00:00
-- url     : https://prove2.me/theorems/9a75bb5e-0c33-5631-9cc3-4473baddc5c4
-- title:
--   Structure — special values contain every abelian extension
-- statement:
--   The core generation property of an analytic generator: every finite abelian extension L/K is contained in the field generated over K by the special values. A structural consequence of the AnalyticGenerator definition (the Jugendtraum property).
-- source:
--   https://lefttosolve.com/p/wpc-hilbert-twelfth-problem ; https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-hilbert-twelfth-problem.lean

import Mathlib
import Definitions.hex_f1.hex_4e.Def_HilbertTwelfth_AnalyticGenerator

namespace HilbertTwelfth
theorem special_values_generate_abelian (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (g : AnalyticGenerator K) (L : IntermediateField K ℂ) (hL : IsGalois K L)
    (hab : ∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) :
    L ≤ IntermediateField.adjoin K (g.f '' g.specialPoints) := by sorry
end HilbertTwelfth
