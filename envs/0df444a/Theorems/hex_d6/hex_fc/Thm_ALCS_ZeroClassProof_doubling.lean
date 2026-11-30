-- Prove2me | Theorems.hex_d6.hex_fc.Thm_ALCS_ZeroClassProof_doubling
-- name    : ALCS.ZeroClassProof.doubling
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:45.74014+00:00
-- url     : https://prove2.me/theorems/d6fc7a76-e852-4faa-9823-eb4d7c0694ae
-- title:
--   Zero Class Proof: doubling
-- statement:
--   Step 1, the doubling inequality `eq:doubling`: for `h ≥ 0` and `‖u‖ ≤ 1`,
--   `2 ‖Φ_h u‖ ≤ κ(2h) + ‖T_h (Φ_h u) - Φ_h u‖`, obtained by playing `u` twice in a row.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ZeroClass.lean#L62-L86
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ZeroClass.lean#L62-L86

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

theorem ALCS.ZeroClassProof.doubling {h : ℝ} (hh : 0 ≤ h) (u : Lp U ∞ muPlus)
    (hu : ‖u‖ ≤ 1) :
    2 * ‖S.Φ h u‖ ≤ ‖S.Φ (2 * h)‖ +
      ‖S.T h (S.Φ h u) - S.Φ h u‖ := by sorry
