-- Prove2me | Theorems.hex_67.hex_5c.Thm_UpperTheory_V_Hi_Up_normLt
-- name    : UpperTheory.V.Hi.Up.normLt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:29:23.517213+00:00
-- url     : https://prove2.me/theorems/675cac41-4c43-4d5f-b78d-4fcf033d71e3
-- title:
--   Up: norm Lt
-- statement:
--   The Up construction uses the norm Lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/UpOperatorEigenvalues/EigChar.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/UpOperatorEigenvalues/EigChar.lean#L104-L107

import Definitions.hex_82.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckeCommRing
import Definitions.hex_b1.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_HeckeRestr
import Definitions.hex_32.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_HeckeModel
import Definitions.hex_79.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLtOne
import Definitions.hex_9a.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_UpOperatorEigenvalues_EigChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Hi Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.Up
open Polynomial

theorem UpperTheory.V.Hi.Up.normLt {l : ℕ} [Fact l.Prime] {O R : Type} [CommRing O] [Algebra ℤ_[l] O]
    [Algebra O (PadicAlgCl l)] [IsScalarTower ℤ_[l] O (PadicAlgCl l)] [CommRing R] [IsLocalRing R] [Algebra O R]
    (y : R →ₐ[O] PadicAlgCl l) (a : R) (ha : a ∈ maximalIdeal R) : ‖y a‖ < 1 := by sorry
