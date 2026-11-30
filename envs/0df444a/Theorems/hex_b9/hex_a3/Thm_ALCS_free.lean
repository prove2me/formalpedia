-- Prove2me | Theorems.hex_b9.hex_a3.Thm_ALCS_free
-- name    : ALCS.free
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:40.59115+00:00
-- url     : https://prove2.me/theorems/b9a3a2f8-06d5-5410-8677-727910ce8815
-- title:
--   ALCS: free
-- statement:
--   **Lemma 2.1** (`lem:Phi-properties`), free evolution `eq:free`:
--   `Φ (τ + t) (u ⋄_τ 0) = T t (Φ τ u)`, i.e. once the input is switched off, the state evolves
--   freely. (Composition with `v = 0`.)
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Definitions.lean#L97-L101
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Definitions.lean#L97-L101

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

theorem ALCS.free (τ t : ℝ) (hτ : 0 ≤ τ) (ht : 0 ≤ t) (u w : Lp U p muPlus)
    (hw : ⇑w =ᵐ[muPlus] concat τ ⇑u ⇑(0 : Lp U p muPlus)) :
    S.Φ (τ + t) w = S.T t (S.Φ τ u) := by sorry
