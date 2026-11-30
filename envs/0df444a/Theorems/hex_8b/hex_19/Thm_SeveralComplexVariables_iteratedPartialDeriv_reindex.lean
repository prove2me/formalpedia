-- Prove2me | Theorems.hex_8b.hex_19.Thm_SeveralComplexVariables_iteratedPartialDeriv_reindex
-- name    : SeveralComplexVariables.iteratedPartialDeriv_reindex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:18:10.790249+00:00
-- url     : https://prove2.me/theorems/8b1937d7-e4f0-5e6f-bb64-d55f8e84a878
-- title:
--   Several Complex Variables: iterated Partial Deriv reindex
-- statement:
--   All iterated coordinate derivatives are natural under coordinate reindexing.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Reindex.lean#L39-L49
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Reindex.lean#L39-L49

module
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Definitions.hex_97.hex_8a.Def_SeveralComplexVariables_Reindex
set_option autoImplicit true
@[expose] public section
public section
open Complex Function MeasureTheory Set
open scoped Classical Real
open SeveralComplexVariables
variable {ι κ F : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
omit [Fintype ι] [Fintype κ]

theorem SeveralComplexVariables.iteratedPartialDeriv_reindex (e : κ ≃ ι) (f : (κ → ℂ) → F) (is : List ι)
    (z : ι → ℂ) :
    iteratedPartialDeriv is (fun w => f (w ∘ e)) z =
      iteratedPartialDeriv (is.map e.symm) f (z ∘ e) := by sorry
