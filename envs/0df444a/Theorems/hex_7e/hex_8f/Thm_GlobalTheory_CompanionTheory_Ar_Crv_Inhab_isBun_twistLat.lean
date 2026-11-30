-- Prove2me | Theorems.hex_7e.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_Crv_Inhab_isBun_twistLat
-- name    : GlobalTheory.CompanionTheory.Ar.Crv.Inhab.isBun_twistLat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:41:38.203809+00:00
-- url     : https://prove2.me/theorems/7e8f4538-ef7b-4af8-997e-a6cbb2a5196a
-- title:
--   Inhab: is Bun twist Lat
-- statement:
--   The Inhab construction uses the is Bun twist Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsSplitGaussChars.lean#L480-L485
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsSplitGaussChars.lean#L480-L485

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
variable (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module (RatFunc k) V]
  [FiniteDimensional (RatFunc k) V]

theorem GlobalTheory.CompanionTheory.Ar.Crv.Inhab.isBun_twistLat : IsBun (projLine k) (twistLat k V) := by sorry
