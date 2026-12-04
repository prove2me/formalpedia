-- Prove2me | Theorems.hex_b5.hex_78.Thm_UpperTheory_V_Loc_SpFlag_adj_mul
-- name    : UpperTheory.V.Loc.SpFlag.adj_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:52:12.187001+00:00
-- url     : https://prove2.me/theorems/b5787f38-b23b-507c-84d7-4a547034f48c
-- title:
--   Sp Flag: adj mul
-- statement:
--   The Sp Flag construction uses the adj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpFlag.lean#L172-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpFlag.lean#L172-L180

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

theorem UpperTheory.V.Loc.SpFlag.adj_mul (A B : M4 R) : adj (A * B) = adj B * adj A := by sorry
