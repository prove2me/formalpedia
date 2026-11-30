-- Prove2me | Theorems.hex_aa.hex_c5.Thm_UpperTheory_V_TR_expU_add
-- name    : UpperTheory.V.TR.expU_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:18:46.986201+00:00
-- url     : https://prove2.me/theorems/aac56db4-c451-5622-8274-9a363df3693e
-- title:
--   TR: exp U add
-- statement:
--   The TR construction uses the exp U add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RChar2.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RChar2.lean#L22-L23

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Definitions.hex_c7.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RChar2
import Theorems.hex_d3.hex_42.Thm_GlobalTheory_CuspRep_expU_add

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

theorem UpperTheory.V.TR.expU_add (z z' : ι → ℝ) : expU (z + z') = expU z * expU z' := by sorry
