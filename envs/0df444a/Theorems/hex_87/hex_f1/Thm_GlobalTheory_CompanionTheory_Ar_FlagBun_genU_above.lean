-- Prove2me | Theorems.hex_87.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_genU_above
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.genU_above
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:16:45.491026+00:00
-- url     : https://prove2.me/theorems/87f11178-3bd1-45bb-88e4-0b91b6683830
-- title:
--   Flag Bun: gen U above
-- statement:
--   The Flag Bun construction uses the gen U above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericFlagOverGenericField.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericFlagOverGenericField.lean#L15-L17

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_61.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagOverGenericField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
open AlgebraicGeometry CategoryTheory
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E] {S : Type} {r : S → ℕ}

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.genU_above (s : S) (l k : Fin (r s)) (h : l < k) : genU Ω r s l k = 0 := by sorry
