-- Prove2me | Theorems.hex_77.hex_ff.Thm_BalanceSpecification_hasVariableSpecification_of_entropyMinimal_synchronized_biBalanced
-- name    : BalanceSpecification.hasVariableSpecification_of_entropyMinimal_synchronized_biBalanced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:09:23.30771+00:00
-- url     : https://prove2.me/theorems/77ff29e3-9dd0-4695-85e3-a383356602be
-- title:
--   Balance Specification: has Variable Specification of entropy Minimal synchronized bi Balanced
-- statement:
--   Entropy minimality and balancedness supply the uniform occurrences needed
--   to glue through a synchronizing word.
--
--   Source: https://github.com/pseudorandom/balance_and_specification/blob/62771ced95e6f431064d40780b623362263ae9e4/BalanceSpecificaton/EntropyMinimal.lean#L117-L130
-- source:
--   https://github.com/pseudorandom/balance_and_specification/blob/62771ced95e6f431064d40780b623362263ae9e4/BalanceSpecificaton/EntropyMinimal.lean#L117-L130

module
public import Definitions.hex_52.hex_c2.Def_BalanceSpecificaton_FactorialEntropy
public import Definitions.hex_c6.hex_05.Def_BalanceSpecificaton_Occurrence
public import Definitions.hex_e5.hex_39.Def_BalanceSpecificaton_Synchronization
public import Mathlib.Tactic
public import Definitions.hex_e8.hex_dc.Def_BalanceSpecificaton_EntropyMinimal
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open BalanceSpecification
open Filter
open scoped Topology
variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]

theorem BalanceSpecification.hasVariableSpecification_of_entropyMinimal_synchronized_biBalanced
    {X : ShiftSpace A} (hEM : EntropyMinimal X) (hS : Synchronized X)
    (hB : BiBalanced (language X)) : HasVariableSpecification X := by sorry
