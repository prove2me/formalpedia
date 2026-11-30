-- Prove2me | Theorems.hex_92.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_Crv_Inhab_isSplit_gaussChars
-- name    : GlobalTheory.CompanionTheory.Ar.Crv.Inhab.isSplit_gaussChars
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:41:41.644223+00:00
-- url     : https://prove2.me/theorems/92ab1e79-07fd-5a3b-a1bc-8a3c8d861afa
-- title:
--   Inhab: is Split gauss Chars
-- statement:
--   The Inhab construction uses the is Split gauss Chars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsSplitGaussChars.lean#L418-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsSplitGaussChars.lean#L418-L464

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped WithZero
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv
variable {K : Type} [Field K] (C : ACurve K)
open GlobalTheory.CompanionTheory.Ar.Crv.Inhab
attribute [local instance] GlobalTheory.CompanionTheory.Ar.Crv.Inhab.factPrimeFive

theorem GlobalTheory.CompanionTheory.Ar.Crv.Inhab.isSplit_gaussChars : IsSplit gaussChars := by sorry
