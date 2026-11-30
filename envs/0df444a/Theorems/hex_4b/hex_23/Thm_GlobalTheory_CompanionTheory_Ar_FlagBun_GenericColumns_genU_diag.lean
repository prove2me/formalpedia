-- Prove2me | Theorems.hex_4b.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_GenericColumns_genU_diag
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns.genU_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:12:04.056142+00:00
-- url     : https://prove2.me/theorems/4b23d291-0930-4246-9aab-93a0bfff1ca4
-- title:
--   Generic Columns: gen U diag
-- statement:
--   The Generic Columns construction uses the gen U diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericFlagFieldChange.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericFlagFieldChange.lean#L59-L61

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_6d.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagFieldChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns.genU_diag (Ω : Type) [Field Ω] {S : Type} (r : S → ℕ) (s : S) (k : Fin (r s)) :
    genU Ω r s k k = 1 := by sorry
