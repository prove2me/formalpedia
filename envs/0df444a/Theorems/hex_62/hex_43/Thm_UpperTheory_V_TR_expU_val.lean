-- Prove2me | Theorems.hex_62.hex_43.Thm_UpperTheory_V_TR_expU_val
-- name    : UpperTheory.V.TR.expU_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:23:18.395279+00:00
-- url     : https://prove2.me/theorems/6243c23d-3726-4ccf-839a-a94c600bfa4b
-- title:
--   TR: exp U val
-- statement:
--   The TR construction uses the exp U val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RChar2.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RChar2.lean#L18-L18

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Definitions.hex_c7.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RChar2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Topology
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.TR
variable {ι : Type} [Fintype ι]
omit [Fintype ι]

theorem UpperTheory.V.TR.expU_val (z : ι → ℝ) (i : ι) : (expU z).val i = Real.exp (z i) := by sorry

attribute [defeq] UpperTheory.V.TR.expU_val
