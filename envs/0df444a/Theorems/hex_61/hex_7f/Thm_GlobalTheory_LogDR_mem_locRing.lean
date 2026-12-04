-- Prove2me | Theorems.hex_61.hex_7f.Thm_GlobalTheory_LogDR_mem_locRing
-- name    : GlobalTheory.LogDR.mem_locRing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:06:42.798937+00:00
-- url     : https://prove2.me/theorems/617f688e-72b0-5f00-917c-2f011f471af2
-- title:
--   Log DR: mem loc Ring
-- statement:
--   The Log DR construction uses the mem loc Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsEulerContraction.lean#L77-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsEulerContraction.lean#L77-L77

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneFormMapEqKaehlerDifferentialMap
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open GlobalTheory.Cartier
open GlobalTheory GlobalTheory.LogDR
variable {X : Scheme.{0}} [IsIntegral X]

theorem GlobalTheory.LogDR.mem_locRing {y : X} {f : X.functionField} : f ∈ locRing y ↔ RegAt y f := by sorry
