-- Prove2me | Theorems.hex_d8.hex_c6.Thm_UpperTheory_V_Z_Win_A4_unlOfOne
-- name    : UpperTheory.V.Z.Win.A4.unlOfOne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T02:47:05.871077+00:00
-- url     : https://prove2.me/theorems/d8c62c8c-9f61-58ab-b7ca-cf8d82d21170
-- title:
--   A4: unl Of One
-- statement:
--   The A4 construction uses the unl Of One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/AdmissibleLevelRestriction/UnlOfOne.lean#L50-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/AdmissibleLevelRestriction/UnlOfOne.lean#L50-L59

import Definitions.hex_2c.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_SplitIrr
import Definitions.hex_a1.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AdmissibleLevelRestriction_UnlOfOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.GalN.V
open UpperTheory.V UpperTheory.V.Z.Win
open scoped Pointwise
open UpperTheory.V.Z.Win.A4

theorem UpperTheory.V.Z.Win.A4.unlOfOne :
    UnlOfOne := by sorry
