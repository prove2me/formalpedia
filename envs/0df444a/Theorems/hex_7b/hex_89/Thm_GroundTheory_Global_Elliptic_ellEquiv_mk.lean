-- Prove2me | Theorems.hex_7b.hex_89.Thm_GroundTheory_Global_Elliptic_ellEquiv_mk
-- name    : GroundTheory.Global.Elliptic.ellEquiv_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:05.097631+00:00
-- url     : https://prove2.me/theorems/7b89b6b8-0dea-514a-9c6f-0a37e191ea66
-- title:
--   Elliptic: ell Equiv mk
-- statement:
--   The Elliptic construction uses the ell Equiv mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupAction.lean#L175-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupAction.lean#L175-L177

import Mathlib
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
variable (K)
attribute [instance] CMCurve.isElliptic
variable {K}
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK

theorem GroundTheory.Global.Elliptic.ellEquiv_mk (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ellEquiv σ hK (ClassGroup.mk K I) = ellOfIdeal σ hK I := by sorry
