-- Prove2me | Theorems.hex_6c.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_Crv_Inhab_gaussChar_star_ne
-- name    : GlobalTheory.CompanionTheory.Ar.Crv.Inhab.gaussChar_star_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:41:38.620834+00:00
-- url     : https://prove2.me/theorems/6ccfd677-4c9a-5119-b2dc-2447144dd628
-- title:
--   Inhab: gauss Char star ne
-- statement:
--   The Inhab construction uses the gauss Char star ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsSplitGaussChars.lean#L400-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsSplitGaussChars.lean#L400-L402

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

theorem GlobalTheory.CompanionTheory.Ar.Crv.Inhab.gaussChar_star_ne : gaussChar (star ⟨0, 1⟩) ≠ gaussChar ⟨0, 1⟩ := by sorry
