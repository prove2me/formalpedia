-- Prove2me | Theorems.hex_8c.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_GenericColumns_genU_gen
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns.genU_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:12:05.770463+00:00
-- url     : https://prove2.me/theorems/8c8456a5-7675-4bd6-83f1-e23e0a142794
-- title:
--   Generic Columns: gen U gen
-- statement:
--   The Generic Columns construction uses the gen U gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericFlagFieldChange.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericFlagFieldChange.lean#L69-L73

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

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns.genU_gen (Ω : Type) [Field Ω] {S : Type} (r : S → ℕ) (q : GenIx r) :
    genU Ω r q.1 q.2.1.1 q.2.1.2 =
      algebraMap (MvPolynomial (GenIx r) Ω) (GenField Ω r) (MvPolynomial.X q) := by sorry
