-- Prove2me | Theorems.hex_4f.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_place_eq_one_of_notMem
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.place_eq_one_of_notMem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:03:29.941977+00:00
-- url     : https://prove2.me/theorems/4f3737c9-627b-59c8-99fd-a0592d663933
-- title:
--   Loc Frame: place eq one of not Mem
-- statement:
--   The Loc Frame construction uses the place eq one of not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlaceEqOneOfNotMem.lean#L167-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlaceEqOneOfNotMem.lean#L167-L169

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

theorem GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.place_eq_one_of_notMem (v : FinitePlace L) {t : 𝓞 L} (ht : t ∉ v.maximalIdeal.asIdeal) :
    v.maximalIdeal.valuation L (t : L) = 1 := by sorry
