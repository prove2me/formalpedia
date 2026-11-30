-- Prove2me | Theorems.hex_d6.hex_c2.Thm_SNumbers_surjective_kolmogorovNumber
-- name    : SNumbers.surjective_kolmogorovNumber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T03:01:56.636703+00:00
-- url     : https://prove2.me/theorems/d6c2f726-f306-5d55-9f70-cf34be105406
-- title:
--   SNumbers: surjective kolmogorov Number
-- statement:
--   **The Kolmogorov numbers are a surjective `s`-number sequence.**
--
--   Source: https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/Injectivity.lean#L282-L286
-- source:
--   https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/Injectivity.lean#L282-L286

module
public import Definitions.hex_ea.hex_a1.Def_SNumbers_Gelfand
public import Definitions.hex_14.hex_0c.Def_SNumbers_Kolmogorov
public import Definitions.hex_2f.hex_e2.Def_SNumbers_Injectivity
set_option autoImplicit true
@[expose] public section
public section
universe u
open scoped Cardinal
open ContinuousLinearMap
open SNumbers
variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
variable {W X Y Z : Type u}
variable [NormedAddCommGroup W] [NormedSpace 𝕜 W]
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

theorem SNumbers.surjective_kolmogorovNumber :
    Surjective (𝕜 := 𝕜) (fun {_X _Y} _ _ _ _ S n => kolmogorovNumber S n) := by sorry
