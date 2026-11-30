-- Prove2me | Theorems.hex_9f.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_Sl_SelfDualCovol_volume_fundamentalDomain_stdBasis
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol.volume_fundamentalDomain_stdBasis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:18:36.287818+00:00
-- url     : https://prove2.me/theorems/9f9ba707-1eb0-4cdc-94e8-600b428d0150
-- title:
--   Self Dual Covol: volume fundamental Domain std Basis
-- statement:
--   The Self Dual Covol construction uses the volume fundamental Domain std Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FundamentalDomainRiemannForm.lean#L25-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FundamentalDomainRiemannForm.lean#L25-L51

import Mathlib
import Definitions.hex_5d.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FundamentalDomainRiemannForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol

theorem GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol.volume_fundamentalDomain_stdBasis (g : ℕ) :
    volume.real (ZSpan.fundamentalDomain (stdBasis g)) = 1 := by sorry
