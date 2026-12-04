-- Prove2me | Theorems.hex_c2.hex_b3.Thm_UpperTheory_V_Loc_SpFlag_aeval_red
-- name    : UpperTheory.V.Loc.SpFlag.aeval_red
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:43:30.946566+00:00
-- url     : https://prove2.me/theorems/c2b3318d-a7dd-50f3-ae8e-4a85f6b3b3fd
-- title:
--   Sp Flag: aeval red
-- statement:
--   The Sp Flag construction uses the aeval red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpFlag.lean#L24-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpFlag.lean#L24-L37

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

theorem UpperTheory.V.Loc.SpFlag.aeval_red (π : R →+* E) {X : M4 R} {c : Fin 4 → R} (H : X.map π = Matrix.diagonal fun a => π (c a)) (p : R[X]) :
    (aeval X p).map π = Matrix.diagonal fun a => π (p.eval (c a)) := by sorry
