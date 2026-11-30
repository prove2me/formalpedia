-- Prove2me | Theorems.hex_8e.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_PB_sigForm_apply_ne_zero
-- name    : GlobalTheory.CompanionTheory.Ar.PB.sigForm_apply_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:11:37.957471+00:00
-- url     : https://prove2.me/theorems/8e91c394-f143-4fe2-9842-b6b31766b00a
-- title:
--   PB: sig Form apply ne zero
-- statement:
--   The PB construction uses the sig Form apply ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GramLogUnitaryTriangularInvariance.lean#L117-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GramLogUnitaryTriangularInvariance.lean#L117-L118

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_07.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinorsStatement
import Definitions.hex_cb.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramLogUnitaryTriangularInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open Matrix Topology
open scoped ComplexOrder

theorem GlobalTheory.CompanionTheory.Ar.PB.sigForm_apply_ne_zero (N j : ℕ) (a : Fin N) : sigForm N j a ≠ 0 := by sorry
