-- Prove2me | Theorems.hex_51.hex_92.Thm_ALCS_ZeroClassProof_x_moves_tendsto
-- name    : ALCS.ZeroClassProof.x_moves_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:15:09.416929+00:00
-- url     : https://prove2.me/theorems/5192dcdc-983d-50dc-a018-8d401b010b73
-- title:
--   Zero Class Proof: x moves tendsto
-- statement:
--   Second half of `eq:goal`: `‖T_{h_n} x_n - x_n‖ → 0`. By Lemma 2.3
--   (`Phillips.uniform`), `‖(T_{h_n} - Id) S e_n‖ → 0`, and `S e_n` is `2^{-n}`-close to `x_n`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ZeroClass.lean#L612-L661
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ZeroClass.lean#L612-L661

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

theorem ALCS.ZeroClassProof.x_moves_tendsto [CompleteSpace X] :
    Tendsto (fun n => ‖S.T (h S n) (x S n) - x S n‖) atTop (𝓝 0) := by sorry
