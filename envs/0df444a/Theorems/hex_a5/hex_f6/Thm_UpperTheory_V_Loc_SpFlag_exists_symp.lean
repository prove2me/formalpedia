-- Prove2me | Theorems.hex_a5.hex_f6.Thm_UpperTheory_V_Loc_SpFlag_exists_symp
-- name    : UpperTheory.V.Loc.SpFlag.exists_symp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:44:33.324685+00:00
-- url     : https://prove2.me/theorems/a5f6d136-6314-5d5b-a4bc-a1ea94c50e5b
-- title:
--   Sp Flag: exists symp
-- statement:
--   The Sp Flag construction uses the exists symp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpFlag.lean#L205-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpFlag.lean#L205-L306

import Definitions.hex_bc.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsFirstOrderDeformationOfRZero
import Definitions.hex_01.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpFlag
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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

theorem UpperTheory.V.Loc.SpFlag.exists_symp (π : R →+* E) (hπ : ∀ a, π a = 1 → IsUnit a) {X : M4 R} {c : Fin 4 → R} {ν : R}
    (hd : ∀ i j, i ≠ j → IsUnit (c i - c j)) (hu : ∀ i, IsUnit (c i)) (hν : ∀ i, c i.rev * c i = ν) (hX : IsGSp ν X)
    {k : (M4 R)ˣ} (hk : X * k = k * Matrix.diagonal c) (hk1 : (k : M4 R).map π = 1) :
    ∃ h : (M4 R)ˣ, X * h = h * Matrix.diagonal c ∧ (h : M4 R).map π = 1 ∧ IsGSp 1 (h : M4 R) := by sorry
