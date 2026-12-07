-- Prove2me | Theorems.hex_b9.hex_19.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_mapRingHom_injective_9c00032773dc
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_mapRingHom_injective_9c00032773dc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:13:07.569406+00:00
-- url     : https://prove2.me/theorems/b9195276-5863-59b3-8de2-33717689e4b0
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg map Ring Hom injective 9c00032773dc: P2 M Ground Theory Heights  Heights Chowla Selberg map Ring Hom injective 9c00032773dc
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg map Ring Hom injective 9c00032773dc construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg map Ring Hom injective 9c00032773dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdeal.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdeal.lean#L24-L26

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_4c.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealField
import Definitions.hex_51.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrimes
import Definitions.hex_37.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrincipal
import Definitions.hex_38.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_mapRingHom_injective_9c00032773dc {F F' : Type*} [Field F] [Field F'] (ι : F →+* F') :
    Function.Injective (RingOfIntegers.mapRingHom ι) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«mapRingHom_injective» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_mapRingHom_injective_9c00032773dc
