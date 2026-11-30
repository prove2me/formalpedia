-- Prove2me | Theorems.hex_5e.hex_59.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lEi
-- name    : GroundTheory.Automorphic.ArchWhittakerC.coe_lEi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:21:35.107167+00:00
-- url     : https://prove2.me/theorems/5e59593c-6ea8-5099-8502-6aaaff6343b7
-- title:
--   Arch Whittaker C: coe l Ei
-- statement:
--   The Arch Whittaker C construction uses the coe l Ei property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/ExpEqOfHasDerivAt.lean#L116-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/ExpEqOfHasDerivAt.lean#L116-L116

import Mathlib
import Definitions.hex_a2.hex_9e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker
import Definitions.hex_b5.hex_da.Def_GroundTheory_AutomorphicForms_RealGroupsIwasawa
import Definitions.hex_ec.hex_09.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_ExpEqOfHasDerivAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open Matrix NormedSpace Complex MeasureTheory
open scoped Matrix.Norms.L2Operator

theorem GroundTheory.Automorphic.ArchWhittakerC.coe_lEi : ((lEi : gl2C) : Matrix (Fin 2) (Fin 2) ℂ) = !![0, I; 0, 0] := by sorry

attribute [defeq] GroundTheory.Automorphic.ArchWhittakerC.coe_lEi
