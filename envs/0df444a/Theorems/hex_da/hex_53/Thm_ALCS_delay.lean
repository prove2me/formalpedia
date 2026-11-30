-- Prove2me | Theorems.hex_da.hex_53.Thm_ALCS_delay
-- name    : ALCS.delay
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:04:03.0105+00:00
-- url     : https://prove2.me/theorems/da536bd6-1d47-5b11-82ba-44acad4d0e11
-- title:
--   ALCS: delay
-- statement:
--   **Lemma 2.1** (`lem:Phi-properties`), delay `eq:delay`:
--   `Φ (s + t) (0 ⋄_s v) = Φ t v`, i.e. an initial period of zero input has no effect.
--   (Composition with `u = 0`.)
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Definitions.lean#L88-L92
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Definitions.lean#L88-L92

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

theorem ALCS.delay (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (v w : Lp U p muPlus)
    (hw : ⇑w =ᵐ[muPlus] concat s ⇑(0 : Lp U p muPlus) ⇑v) :
    S.Φ (s + t) w = S.Φ t v := by sorry
