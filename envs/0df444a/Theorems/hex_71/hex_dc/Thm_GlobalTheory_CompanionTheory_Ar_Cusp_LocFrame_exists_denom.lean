-- Prove2me | Theorems.hex_71.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_exists_denom
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.exists_denom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:02:08.842005+00:00
-- url     : https://prove2.me/theorems/71dc82c2-adda-5d81-8cdd-723f4c35928f
-- title:
--   Loc Frame: exists denom
-- statement:
--   The Loc Frame construction uses the exists denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlaceEqOneOfNotMem.lean#L143-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlaceEqOneOfNotMem.lean#L143-L161

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_b2.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_SemilocalProjection_HidaSetting
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.exists_denom (v : FinitePlace L) {x : L} (hx : v x ≤ 1) :
    ∃ (s r : 𝓞 L), s ∉ v.maximalIdeal.asIdeal ∧ (s : L) * x = r := by sorry
