-- Prove2me | Theorems.hex_74.hex_de.Thm_SeveralComplexVariables_partialDeriv_reindex
-- name    : SeveralComplexVariables.partialDeriv_reindex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:08:24.317189+00:00
-- url     : https://prove2.me/theorems/74dedfad-f7d4-5a8e-a058-bb014093afd1
-- title:
--   Several Complex Variables: partial Deriv reindex
-- statement:
--   Renaming coordinates renames a coordinate derivative by the inverse equivalence.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Reindex.lean#L31-L35
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Reindex.lean#L31-L35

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

theorem SeveralComplexVariables.partialDeriv_reindex (e : κ ≃ ι) (f : (κ → ℂ) → F) (z : ι → ℂ) (i : ι) :
    partialDeriv i (fun w => f (w ∘ e)) z = partialDeriv (e.symm i) f (z ∘ e) := by sorry
