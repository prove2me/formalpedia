-- Prove2me | Theorems.hex_b7.hex_be.Thm_UpperTheory_V_Loc_SpFlag_sandwich
-- name    : UpperTheory.V.Loc.SpFlag.sandwich
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:40:20.687848+00:00
-- url     : https://prove2.me/theorems/b7be8d09-03ae-5b86-824a-1578bdc45049
-- title:
--   Sp Flag: sandwich
-- statement:
--   The Sp Flag construction uses the sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpFlag.lean#L70-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpFlag.lean#L70-L115

import Definitions.hex_bc.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsFirstOrderDeformationOfRZero
import Definitions.hex_01.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.HV UpperTheory.V.Base IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.SpFlag
open Polynomial
variable {R E : Type} [CommRing R] [CommRing E]

theorem UpperTheory.V.Loc.SpFlag.sandwich {X : M4 R} {h : (M4 R)ˣ} {c : Fin 4 → R} (hd : ∀ i j, i ≠ j → IsUnit (c i - c j))
    (H : X * h = h * Matrix.diagonal c) (M : M4 R) (i j : Fin 4) :
    prj c X j * M * prj c X i = 0 ↔ ((h⁻¹ : (M4 R)ˣ) * M * h : M4 R) j i = 0 := by sorry
