-- Prove2me | Theorems.hex_be.hex_ed.Thm_ALCS_ZeroClassProof_packedOperator_e
-- name    : ALCS.ZeroClassProof.packedOperator_e
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:56.451054+00:00
-- url     : https://prove2.me/theorems/beedbef3-1785-5e0b-99d6-c8dec0b1df8e
-- title:
--   Zero Class Proof: packed Operator e
-- statement:
--   `S e_n = T_{r_n} x_n`: the `n`-th state, after it has evolved freely during the
--   time `r_n` (by `eq:delay` and then `eq:free`).
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ZeroClass.lean#L504-L529
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ZeroClass.lean#L504-L529

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open scoped BigOperators
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS
open ALCS.ZeroClassProof
variable (S : ALCS 𝕜 X U ∞)

theorem ALCS.ZeroClassProof.packedOperator_e (n : ℕ) :
    packedOperator S (Phillips.e n) = S.T (r S n) (x S n) := by sorry
