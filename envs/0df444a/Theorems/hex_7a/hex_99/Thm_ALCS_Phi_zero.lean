-- Prove2me | Theorems.hex_7a.hex_99.Thm_ALCS_Phi_zero
-- name    : ALCS.Phi_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:03:12.74252+00:00
-- url     : https://prove2.me/theorems/7a99f6cc-e8e4-5cd7-ae22-d1fca74ebcef
-- title:
--   ALCS: Phi zero
-- statement:
--   `Φ 0 = 0` (§ 1.2): composition with `τ = t = 0` and `u = v`, since `u ⋄_0 u = u`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Definitions.lean#L67-L74
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Definitions.lean#L67-L74

module
public import Definitions.hex_b8.hex_b5.Def_ALCS_Background_Semigroup
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : ALCS 𝕜 X U p)

theorem ALCS.Phi_zero : S.Φ 0 = 0 := by sorry
